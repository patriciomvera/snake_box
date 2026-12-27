import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s37264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260783) (lf 57349) (lf 57349)) (node (lf 6789194545579406164104) (lf 8855464068462118993960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 134155184283858) (lf 1112518865097424988) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011731837104) (lf 8117360116132747804708) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1294470) (lf 136350046027806) (lf 1294470) (lf 1294470)) (node (lf 134702859460773) (lf 9150611997831264501844) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232520916) (lf 8781442887394336833544) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599003) (lf 8117504244514963456060) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888236557) (lf 139654889193596) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557187765) (lf 720652909616037900) (lf 106115557187765) (lf 106115557187765)) (node (lf 9445746397716005126304) (lf 8191147079233580695564) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70927023743073)) (node (node (lf 10625756967207516209176) (lf 9150611964845915668504) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15369576581) (lf 1153019921635999776) (lf 15369576581) (lf 15369576581)) (node (lf 13429788193594314408036) (lf 9445624763136495632410) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 303117) (lf 9372026952319524274228) (lf 303117) (lf 303117)) (node (lf 8120885273) (lf 5682227753418909384712) (lf 8120885273) (lf 8120885273)) (node (lf 2056371) (lf 8781541981979301953572) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645553180676) (lf 105565196386356) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564823) (lf 8486529217773582450784) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 8191291192222633558024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 8191291226307494019142) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6241624093) (lf 9150296712871999160344) (lf 6241624093) (lf 6241624093)) (node (lf 4228341807) (lf 936825696293617676) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681061) (lf 9445624755439914237964) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002353)) (node (node (lf 1335331) (lf 9297996768450533867548) (lf 1335331) (lf 1335331)) (node (lf 1035945575462789254) (lf 1112497971423395888) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826438291503) (lf 6493992592248802672672) (lf 69826438291503) (lf 69826438291503)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 1144050653250650179) (lf 10134560903) (lf 10134560903)) (node (lf 7449468967) (lf 9371954901322555981888) (lf 7449468967) (lf 7449468967)) (node (lf 6376087579) (lf 7305604282303086018568) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 8117414165925346115632) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797321) (lf 14362935382) (lf 2214797321) (lf 2214797321)) (node (lf 12953526425) (lf 9372026979807314968678) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 6493947545257412608012) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104127525053) (lf 8781641085360360095824) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282853224588) (lf 7896044216647034552344) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221944865) (lf 1112519959240359948) (lf 35738221944865) (lf 35738221944865)) (node (lf 1108016365720846534) (lf 6051252716781923729434) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195139)) (node (node (lf 125905424130181) (lf 900812295054360606) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989319) (lf 1112503469786923068) (lf 6375989319) (lf 6375989319)) (node (lf 1144046262788341934) (lf 9445525687243228184608) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3211601))) (node (node (node (lf 110511187370117) (lf 138548666662936) (lf 110511187370117) (lf 110511187370117)) (node (lf 105564995961000) (lf 1035953272043389028) (lf 105564995961000) (lf 105564995961000)) (node (lf 68725718556701) (lf 9445453616455050592264) (lf 68725718556701) (lf 68725718556701)) (node (lf 991289) (lf 8191345257408394657840) (lf 991289) (lf 991289))) (node (node (lf 10404369013426366930962) (lf 136353804124246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1548349) (lf 1112492471180820488) (lf 1548349) (lf 1548349)) (node (lf 6510223393) (lf 8707583855704349605900) (lf 6510223393) (lf 6510223393)) (node (lf 141304358985919) (lf 9445804944504986124382) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 8191210140627843104918) (lf 8855392002071987912728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197728417) (lf 806234503990509600) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621361843396968488) (lf 8117360110635189665818) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3326221)) (node (node (lf 15503515783) (lf 1035937876733116456) (lf 15503515783) (lf 15503515783)) (node (lf 6107603027) (lf 1112519963132674118) (lf 6107603027) (lf 6107603027)) (node (lf 62129722499121) (lf 8707800039481580060704) (lf 62129722499121) (lf 62129722499121)) (lf 3211615)))) (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 828759099802173576) (lf 9150666016837537234984) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 122609976631495) (lf 1153057309057876060) (lf 122609976631495) (lf 122609976631495)) (node (lf 111830139851395718072385586) (lf 9445525689442251440164) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 8486511197877514797142) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1135030266232471708) (lf 8117414143935113560072) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816699) (lf 9445669817824467091516) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878299) (lf 7084252369413516525592) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021021) (lf 806234502648332300) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 7305757406889440149516) (lf 15504023779) (lf 15504023779)) (lf 70926889590881)) (node (node (lf 123705863954585) (lf 9298239960631389061144) (lf 123705863954585) (lf 123705863954585)) (node (lf 125358554284164) (lf 891811143516471332) (lf 125358554284164) (lf 125358554284164)) (node (lf 139104396091621) (lf 8781587012478017601562) (lf 139104396091621) (lf 139104396091621)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (node (lf 892941) (lf 9150620990736868098106) (lf 892941) (lf 892941)) (node (lf 8120967193) (lf 6936606350433440595976) (lf 8120967193) (lf 8120967193)) (node (lf 9224480056518695862450) (lf 8707800041680603316260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893331) (lf 123157785346106) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 9150666047623862812768) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 8191345235418162102280) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180253) (lf 8191345269503022563398) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682651) (lf 7822176175558769311768) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341855) (lf 990868891822161932) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 8781587004781436207116) (lf 15906676901) (lf 15906676901)) (lf 141304224751809)) (node (node (lf 15235063971) (lf 1080973872201596956) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 1112503468981616688) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361578709332299202606) (lf 8117306070738196004896) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3211591))) (node (node (node (lf 1368199) (lf 92369177608216) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 9372026958916594040896) (lf 12819243183) (lf 12819243183)) (node (lf 16846135515) (lf 8707556831907562078216) (lf 16846135515) (lf 16846135515)) (node (lf 2023543) (lf 9445579739234849751088) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929289) (lf 16644636792) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 9372063014101892137072) (lf 16711622809) (lf 16711622809)) (node (lf 8657838175) (lf 8117261023746805940236) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513899808129212) (lf 9445732879214366670928) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805829787) (lf 9298023787849274884120) (lf 10805829787) (lf 10805829787)) (node (lf 96718788228421268288241712) (lf 1112477079225761818) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584145509) (lf 7674566195271317061658) (lf 7584145509) (lf 7584145509)) (lf 3383707)) (node (node (lf 1026913085091496068) (lf 9150539910550412492830) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1513271053890756686) (lf 1062952878165819452) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202605) (lf 8191201133424225517600) (lf 70926084202605) (lf 70926084202605)) (lf 3342673))) (node (node (node (lf 900812293645844612) (lf 105563585773596) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564880040) (lf 1117019164847833190) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492372788973043740) (lf 7674584199774221926408) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284664) (lf 8707863098672456384560) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064504349) (lf 1112503466297262088) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 6936714439023520940044) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099734106302)) (node (node (lf 53328528793629) (lf 8265105198911463276568) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197630113) (lf 891811143248035872) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 9445525683944693301274) (lf 7449976939) (lf 7449976939)) (lf 3277077)) (node (node (lf 26940786647049) (lf 1144024267790204968) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 1112510068198965328) (lf 14698602707) (lf 14698602707)) (node (lf 70926083956785) (lf 8707854082677108604960) (lf 70926083956785) (lf 70926083956785)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 876603) (lf 7084387492795500675124) (lf 876603) (lf 876603)) (node (lf 1108007568553951382) (lf 1112519964743286878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007251) (lf 8191201135623248773156) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 9150611998930776129622) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 9445579717244617195528) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727732019293) (lf 9445723861019995635772) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2214830093) (lf 8486204919017992585240) (lf 2214830093) (lf 2214830093)) (node (lf 864795044787683484) (lf 846775145632071692) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15504007331) (lf 8707709956493916209164) (lf 15504007331) (lf 15504007331)) (lf 70926621089889)) (node (node (lf 123708011454621) (lf 7084261378811794538524) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027664488512300269574) (lf 990890335318802468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554371817700) (lf 8781641055673546145818) (lf 138554371817700) (lf 138554371817700)) (lf 3359031))) (node (node (node (lf 1351813) (lf 1080947480969371672) (lf 1351813) (lf 1351813)) (node (lf 4094042125) (lf 9371900858127027437632) (lf 4094042125) (lf 4094042125)) (node (lf 1549304248956272664) (lf 8190984947447971807240) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389566517) (lf 8707854084876131860516) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 116561118134336) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 9372063005305799114848) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 8707863076682223829000) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719069) (lf 8707863110767084290118) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914654638221) (lf 8486258962213521129496) (lf 103914654638221) (lf 103914654638221)) (node (lf 17114341567) (lf 1112511163147206668) (lf 17114341567) (lf 17114341567)) (node (lf 7449927779) (lf 8781641047976964751372) (lf 7449927779) (lf 7449927779)) (lf 141303956119745)) (node (node (lf 3557105701) (lf 8855473069064303984668) (lf 3557105701) (lf 3557105701)) (node (lf 876623) (lf 1112511165563125808) (lf 876623) (lf 876623)) (node (lf 140203907735727) (lf 9445471644047699640352) (lf 140203907735727) (lf 140203907735727)) (lf 3342663))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410598) (lf 1008923977697722454) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070875) (lf 6493974564656153624584) (lf 14967070875) (lf 14967070875)) (node (lf 974935) (lf 8707755012281399296048) (lf 974935) (lf 974935))) (node (node (lf 101165808427158) (lf 123159530176596) (lf 101165808427158) (lf 101165808427158)) (node (lf 4228341787) (lf 1112466082901360648) (lf 4228341787) (lf 4228341787)) (node (lf 70925010329633) (lf 9445426597056309575692) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023824991) (lf 8707863122861712195676) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 12819112095) (lf 1026930676404617240) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 891811142845382682) (lf 106115691421857) (lf 106115691421857)) (node (lf 7584145449) (lf 6493992588950267789338) (lf 7584145449) (lf 7584145449)) (lf 3260681)) (node (node (lf 1368103) (lf 9371729708147047514152) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756686) (lf 936857586157355078) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584210993) (lf 7674737335355692335136) (lf 7584210993) (lf 7584210993)) (lf 3440987))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 1135043458961997944) (lf 1482931) (lf 1482931)) (node (lf 123709890977949) (lf 8781388844198808289288) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615707) (lf 9445795912016963928112) (lf 8389615707) (lf 8389615707))) (node (node (lf 120409073901723) (lf 136354743648356) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860061) (lf 1062947927477813256) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490593) (lf 8191093036038052151308) (lf 141302345490593) (lf 141302345490593)) (lf 2105473)) (node (node (lf 35736342732825) (lf 9298122867041077215256) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595480224) (lf 990890335050367008) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726115) (lf 8191201130125690634266) (lf 15906726115) (lf 15906726115)) (lf 3195163)) (node (node (lf 3825541129) (lf 9150539916047970631720) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 1112518864292118608) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 8781650066171335786528) (lf 141303419363537) (lf 141303419363537)) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 499761) (lf 8855473082258443518004) (lf 499761) (lf 499761)) (node (lf 8120885333) (lf 1112519965682810988) (lf 8120885333) (lf 8120885333)) (node (lf 2023635) (lf 7674737337554715590692) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931263069306884) (lf 136350717116456) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564851) (lf 9371981935014948159574) (lf 1564851) (lf 1564851)) (node (lf 69825364451359) (lf 8707754990291166740488) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727329366109) (lf 8781713131959281877052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521677) (lf 7822131139562495524888) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898681500) (lf 891789700019830796) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7315693667) (lf 8117459182130410602508) (lf 7315693667) (lf 7315693667)) (lf 116061638510497148659695712)) (node (node (lf 8265006124671624773784) (lf 8855193845887406506012) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023044231) (lf 1112519960850972708) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826572574827) (lf 9445732849527552720922) (lf 69826572574827) (lf 69826572574827)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 138551887888451) (lf 4764803079) (lf 4764803079)) (node (lf 7315169293) (lf 9150548936441364922432) (lf 7315169293) (lf 7315169293)) (node (lf 8255152219) (lf 5903651732698609958920) (lf 8255152219) (lf 8255152219)) (node (lf 16712114389) (lf 8781650068370359042084) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642887) (lf 131954281152576) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 9150666049822886068324) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 9445795890026731372552) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224522429) (lf 9445795924111591833670) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 846764701413228684) (lf 8264925054926368129048) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819226783) (lf 1112518859728715788) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 9445732841830971326476) (lf 6912794663) (lf 6912794663)) (lf 9482770506747171569856)) (node (node (lf 99517145063587) (lf 9372026939125384740892) (lf 99517145063587) (lf 99517145063587)) (node (lf 1917146) (lf 1112519961656279088) (lf 1917146) (lf 1917146)) (node (lf 140203773452463) (lf 8117360113933724549152) (lf 140203773452463) (lf 140203773452463)) (lf 3260747))) (node (node (node (lf 1188972293469052932) (lf 123155503644696) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106114751783081) (lf 1144031966519083094) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810525) (lf 8117288043145546956808) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 8191291214212866113584) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 1112477078017802248) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313297) (lf 7305631306099873546252) (lf 70925010313297) (lf 70925010313297)) (node (lf 69826438225983) (lf 9445795936206219739228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819095707) (lf 1144024266716463128) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 1112510064575086618) (lf 106115557171377) (lf 106115557171377)) (node (lf 8120999977) (lf 8707601877799440515098) (lf 8120999977) (lf 8120999977)) (lf 3195149)) (node (node (lf 11745419427) (lf 9371783751342576058408) (lf 11745419427) (lf 11745419427)) (node (lf 15034097864) (lf 999907980940656710) (lf 15034097864) (lf 15034097864)) (node (lf 8657969261) (lf 8781541979780278698016) (lf 8657969261) (lf 8657969261)) (lf 3277149))) (node (node (node (lf 1155204) (lf 116558836432926) (lf 1155204) (lf 1155204)) (node (lf 1482805) (lf 8486466160781729382484) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 7674638242969750470664) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 8191246184813662093372) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983818403986) (lf 138554572243056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8389140541) (lf 1153019920025387016) (lf 8389140541) (lf 8389140541)) (node (lf 141302345375905) (lf 6936768482219049484300) (lf 141302345375905) (lf 141302345375905)) (lf 70927023841345)) (node (node (lf 10625756950164884652056) (lf 9150593950447406153752) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 680003) (lf 1062947929088426016) (lf 680003) (lf 680003)) (node (lf 1126030764565946594) (lf 8117459189826991996954) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3326235)) (node (node (lf 101716705222821) (lf 8486511172588747358248) (lf 101716705222821) (lf 101716705222821)) (node (lf 761941) (lf 1153057308252569680) (lf 761941) (lf 761941)) (node (lf 141303419347121) (lf 9445804910420125663264) (lf 141303419347121) (lf 141303419347121)) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 9150611973642008690728) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1761367) (lf 1071977669606621276) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 8191147092427720228900) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1425542) (lf 138549069316126) (lf 1425542) (lf 1425542)) (node (lf 846777897163571364) (lf 9298239993616737894484) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1008927827197329564) (lf 9445525674049088651272) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980598971) (lf 8191291220809935880252) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477275) (lf 5829873772398985314328) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557187741) (lf 806232303625043980) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564843680) (lf 8707655913298387664908) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023743041)) (node (node (lf 88521357631641) (lf 8855473066865280729112) (lf 88521357631641) (lf 88521357631641)) (node (lf 15302557896) (lf 1153057305031344160) (lf 15302557896) (lf 15302557896)) (node (lf 132507057873125) (lf 8117504225823265783834) (lf 132507057873125) (lf 132507057873125)) (lf 3293473))) (node (node (node (lf 106501) (lf 3211649) (lf 106501) (lf 106501)) (node (lf 892965) (lf 1135017069743407162) (lf 892965) (lf 892965)) (node (lf 8120967253) (lf 5903588682303826657288) (lf 8120967253) (lf 8120967253)) (node (lf 1859795) (lf 9445624768634053771300) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (node (lf 2023615) (lf 8855464099248444571744) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424395685918) (lf 8707800026287440527368) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224768237) (lf 8707800060372300988486) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51131384569869) (lf 6420223625954293252120) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341791) (lf 1112503466565697548) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 8117504218126684389388) (lf 15369789605) (lf 15369789605)) (lf 141304359002337)) (node (node (lf 303139) (lf 8265006121918684200988) (lf 303139) (lf 303139)) (node (lf 126458200121478) (lf 936845484885434416) (lf 126458200121478) (lf 126458200121478)) (node (lf 110621361578709332567834702) (lf 6936714450018637217824) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 1144052852273938499) (lf 11208302727) (lf 11208302727)) (node (lf 7449600047) (lf 9150620994035402981440) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961242) (lf 7674539163777948139528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443547861) (lf 8191201142220318539824) (lf 16443547861) (lf 16443547861))) (node (node (lf 270361) (lf 15034024032) (lf 270361) (lf 270361)) (node (lf 16711688377) (lf 9298276032309361573990) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 6936669403027247153164) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 9445723872015111913552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 8855274908481676066840) (lf 1302559) (lf 1302559)) (node (lf 70922862567473) (lf 1153019920293822476) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108016365720846502) (lf 6493974574551758274586) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227907)) (node (node (lf 125906229436549) (lf 7822176178857304195102) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 1112510066856788028) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983726) (lf 7305757417884556427296) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3244369))) (node (node (node (lf 110512261243017) (lf 139648178307096) (lf 110512261243017) (lf 110512261243017)) (node (lf 1080969475564880040) (lf 1080989268317175908) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441861204) (lf 6493992579054663139336) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283577) (lf 8707854091473201627184) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 87421711769747) (lf 139652339056726) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026805) (lf 891811141637423112) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838113) (lf 8781370831999322030092) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887647) (lf 9445804952201567518828) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1318945) (lf 9150539907251877609496) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 806241101060374560) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361844068073512) (lf 8191147086930162090010) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3178773)) (node (node (lf 8486285992611741450374) (lf 1080973873006903336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430150867) (lf 1153030368271532102) (lf 14430150867) (lf 14430150867)) (node (lf 8657969233) (lf 8781587015776552484896) (lf 8657969233) (lf 8657969233)) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 828759099802157192) (lf 9372026945722454507560) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 122609976631447) (lf 1062971569863491678) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023669) (lf 7305757420083579682852) (lf 2023669) (lf 2023669))) (node (node (lf 221203) (lf 13423149096) (lf 221203) (lf 221203)) (node (lf 516153) (lf 8855446079352376918102) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 8191201120230085984264) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8191345264005464424508) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241361947) (lf 7822122132363240767512) (lf 6241361947) (lf 6241361947)) (node (lf 106115557138589) (lf 1112479277309526028) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772459235) (lf 7674692288364302270476) (lf 15772459235) (lf 15772459235)) (lf 70926889590849)) (node (node (lf 123708011454623) (lf 9372026936926361485336) (lf 123708011454623) (lf 123708011454623)) (node (lf 15302557828) (lf 1112497970618089508) (lf 15302557828) (lf 15302557828)) (node (lf 1135039063399416036) (lf 9445669799132769419290) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440943))) (node (node (node (lf 1122437) (lf 16107044931) (lf 1122437) (lf 1122437)) (node (lf 4094042149) (lf 1135017070146060352) (lf 4094042149) (lf 4094042149)) (node (lf 1549304248956272724) (lf 7305541231908302716936) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2007157) (lf 8781587017975575740452) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 125356808634426) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 9298240000213807661152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 8707854069482969071624) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180221) (lf 8707854103567829532742) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 7895963151853741735960) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 1112510063635562508) (lf 12953575611) (lf 12953575611)) (node (lf 16443547813) (lf 9445669791436188024844) (lf 16443547813) (lf 16443547813)) (lf 141304224686305)) (node (node (lf 15235080355) (lf 1117002669220626460) (lf 15235080355) (lf 15235080355)) (node (lf 14027399305) (lf 990890336124108848) (lf 14027399305) (lf 14027399305)) (node (lf 110621361574202983892762670) (lf 8191093047033168429088) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3227975))) (node (node (node (lf 1630343) (lf 95667712540696) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 9298276011418640646208) (lf 16040468655) (lf 16040468655)) (node (lf 14832853147) (lf 8781343808202534502408) (lf 14832853147) (lf 14832853147)) (node (lf 991351) (lf 7674737344151785357360) (lf 991351) (lf 991351))) (node (node (lf 101715631349897) (lf 16913072252) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405299277976) (lf 9372081028500401651824) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338081) (lf 8191048000041778364428) (lf 6510338081) (lf 6510338081)) (node (lf 9335178535360133824700) (lf 8781713142954398154832) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014166282395) (lf 9371810764144247308312) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241696) (lf 806234503587856410) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121016421) (lf 8117288053041151606810) (lf 8121016421) (lf 8121016421)) (lf 3178761)) (node (node (lf 8412526037914533249156) (lf 8412724190796216795166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184724396580942) (lf 1112518862949941308) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129856946257) (lf 8707709967489032486944) (lf 62129856946257) (lf 62129856946257)) (lf 3211609))) (node (node (node (lf 7379454317793297612932) (lf 13423050780) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131954281685160) (lf 1135033563357347942) (lf 131954281685160) (lf 131954281685160)) (node (lf 12839492374438441811996) (lf 8117306057544056471560) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905708437688) (lf 8781650074967428808752) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120409073885339) (lf 136354475212896) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570860085) (lf 990890333439754248) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 7305649320498383061004) (lf 123710025212065) (lf 123710025212065)) (lf 9445881521099733975230)) (node (node (lf 35736342749209) (lf 8486466127796380549144) (lf 35736342749209) (lf 35736342749209)) (node (lf 7121298999747529801888) (lf 1112497970349654048) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 893035) (lf 7305757414586021543962) (lf 893035) (lf 893035)) (lf 3326229)) (node (node (lf 3288670245) (lf 7896161319033439420456) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 999913478498795600) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 8781641058972081029152) (lf 141303419363565) (lf 141303419363565)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 3959808035) (lf 9297996781644673400884) (lf 3959808035) (lf 3959808035)) (node (lf 1108003719927611542) (lf 1153043562411065438) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007219) (lf 8707709969688055742500) (lf 2007219) (lf 2007219))) (node (node (lf 945853788618670227) (lf 125355600674856) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515687) (lf 8855473100950141190230) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 7674737322161552801800) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 8707863105269526151228) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4093911069) (lf 8855139800492854706200) (lf 4093911069) (lf 4093911069)) (node (lf 1135012671898730676) (lf 1112492471449255948) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15772442787) (lf 8781496932788888633356) (lf 15772442787) (lf 15772442787)) (lf 70926621089857)) (node (node (lf 123708011454617) (lf 8264852999531353325596) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736546106338197510) (lf 999897534573559844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573168868) (lf 9445723842328297963546) (lf 138554573168868) (lf 138554573168868)) (lf 3408183))) (node (node (node (lf 1105927) (lf 109964048228416) (lf 1105927) (lf 1105927)) (node (lf 7315365937) (lf 8265105220901695832128) (lf 7315365937) (lf 7315365937)) (node (lf 1549304248956256280) (lf 8707493781512778776584) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 7852433461) (lf 8781641061171104284708) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 117660629778496) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 9372081019704308629600) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479638) (lf 8781650052977196253192) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224719037) (lf 8781650087062056714310) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506840682637) (lf 8855193843688383250456) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325103) (lf 1062926485121556492) (lf 12819325103) (lf 12819325103)) (node (lf 6913024071) (lf 9445723834631716569100) (lf 6913024071) (lf 6913024071)) (lf 141303419248833)) (node (node (lf 6778331173) (lf 9150620974244193681436) (lf 6778331173) (lf 6778331173)) (node (lf 876635) (lf 1062946276330856496) (lf 876635) (lf 876635)) (node (lf 140203773485287) (lf 6936768493214165762080) (lf 140203773485287) (lf 140203773485287)) (lf 3162443))) (node (node (node (lf 1188963496369373188) (lf 13423018008) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450033) (lf 1035945575461994582) (lf 1450033) (lf 1450033)) (node (lf 14698569883) (lf 6936696422425988169736) (lf 14698569883) (lf 14698569883)) (node (lf 2040055) (lf 8781541988576371720240) (lf 2040055) (lf 2040055))) (node (node (lf 101165338640520) (lf 125358553464916) (lf 101165338640520) (lf 101165338640520)) (node (lf 94905178124558541550665754) (lf 806229004821676040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321745) (lf 6051252709085342334988) (lf 6510321745) (lf 6510321745)) (node (lf 70927023726687) (lf 8781650099156684619868) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14966595743) (lf 1035937875659374616) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 936847139119169562) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121016361) (lf 6936714446720102334490) (lf 8121016361) (lf 8121016361)) (lf 3293449)) (node (node (lf 3154452519) (lf 8855247895680004816936) (lf 3154452519) (lf 3154452519)) (node (lf 184725470445649) (lf 1112503470458011718) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202577) (lf 8117459193125526880288) (lf 70926084202577) (lf 70926084202577)) (lf 3178845))) (node (node (node (lf 147336437276676) (lf 126454307012636) (lf 147336437276676) (lf 147336437276676)) (node (lf 1532083) (lf 1144050658216755320) (lf 1532083) (lf 1532083)) (node (lf 139103053766869) (lf 9445471630853560107016) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 9445804919216218685488) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362575925) (lf 1112518859460280328) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474257) (lf 8707601870102859120652) (lf 141302345474257) (lf 141302345474257)) (lf 70927023841401)) (node (node (lf 53330676293661) (lf 9371909843336049639448) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933327044768) (lf 1112510064977739808) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846266603) (lf 8707709964190497603610) (lf 16846266603) (lf 16846266603)) (lf 3244315)) (node (node (lf 97318121824421) (lf 8265105207707556298792) (lf 97318121824421) (lf 97318121824421)) (node (lf 6241820755) (lf 1071971072536854608) (lf 6241820755) (lf 6241820755)) (node (lf 141303419363505) (lf 9445732852826087604256) (lf 141303419363505) (lf 141303419363505)) (lf 3228009)))) (node (node (node (node (lf 89070240841860) (lf 3539325) (lf 89070240841860) (lf 89070240841860)) (node (lf 401421) (lf 9150620987438333214772) (lf 401421) (lf 401421)) (node (lf 5839167513) (lf 1153051258992459884) (lf 5839167513) (lf 5839167513)) (node (lf 2023603) (lf 8117459195324550135844) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046451145162756) (lf 138549740404776) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466535) (lf 9150666042126304673878) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 8781541966586139164680) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 9445795918614033694780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384602653) (lf 7895918115857467949080) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592315) (lf 1112497969007476748) (lf 4362592315) (lf 4362592315)) (node (lf 7852630117) (lf 8191246158425383026700) (lf 7852630117) (lf 7852630117)) (lf 116061638510497148122693696)) (node (node (lf 1008911880453079196) (lf 9150341751067296202780) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126458200129735) (lf 1153019921904435236) (lf 126458200129735) (lf 126458200129735)) (node (lf 69826572574823) (lf 8781713113267584204826) (lf 69826572574823) (lf 69826572574823)) (lf 3440955))) (node (node (node (lf 4764917767) (lf 1080987063388209219) (lf 4764917767) (lf 4764917767)) (node (lf 7315365901) (lf 8855446067257749012544) (lf 7315365901) (lf 7315365901)) (node (lf 6241869851) (lf 6051225685288554807304) (lf 6241869851) (lf 6241869851)) (node (lf 16712114357) (lf 9445732855025110859812) (lf 16712114357) (lf 16712114357))) (node (node (lf 7895918115861830975622) (lf 136352327729216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 9372026978707803340900) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 9445804897225986129928) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139104664527069) (lf 9445804931310846591046) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 7084360455804573614104) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325167) (lf 1071933684510515212) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 8781713105571002810380) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506746634698944)) (node (node (lf 125905424130211) (lf 9298275991627431346204) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465223) (lf 1153019922709741616) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262788374758) (lf 8191147090228696973344) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3293515))) (node (node (node (lf 92919001325703) (lf 126454038577176) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030849705) (lf 1035951073020133472) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057749) (lf 8191075019440519381000) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 8707800048277673082928) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 806234502379896840) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555735073) (lf 7674566187574735667212) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711704186634747966) (lf 9445804943405474496604) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966579355) (lf 7896161310237346398232) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171361) (lf 999897533902471194) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121098281) (lf 6936768489915630878746) (lf 8121098281) (lf 8121098281)) (lf 3244301)) (node (node (lf 15503515811) (lf 954873083440300072) (lf 15503515811) (lf 15503515811)) (node (lf 16107839688) (lf 1062958375723958342) (lf 16107839688) (lf 16107839688)) (node (lf 7584194641) (lf 9445624766435030515744) (lf 7584194641) (lf 7584194641)) (lf 3293533))) (node (node (node (lf 1278093) (lf 117658348077086) (lf 1278093) (lf 1278093)) (node (lf 4094074917) (lf 9150548947436481200212) (lf 4094074917) (lf 4094074917)) (node (lf 123709890928797) (lf 8117360100739585015816) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255135803) (lf 8707755018878469062716) (lf 8255135803) (lf 8255135803))) (node (node (lf 981886983952621714) (lf 139654083887216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094074909) (lf 1153057303420731400) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 7305703363693911605260) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023808625)) (node (node (lf 87046201075363972919820312) (lf 9371954879332323426328) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 811075) (lf 1112518861070893088) (lf 811075) (lf 811075)) (node (lf 1941613) (lf 8191246166121964421146) (lf 1941613) (lf 1941613)) (lf 3178785)) (node (node (lf 97318121808009) (lf 8855446054063609479208) (lf 97318121808009) (lf 97318121808009)) (node (lf 958549) (lf 999920075568562268) (lf 958549) (lf 958549)) (node (lf 132507057660081) (lf 6936768495413189017636) (lf 132507057660081) (lf 132507057660081)) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (node (lf 792726454291169416) (lf 8855473075661373751336) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376054855) (lf 1112519964609069148) (lf 6376054855) (lf 6376054855)) (node (lf 1153054011731607728) (lf 8707655926492527198244) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1425566) (lf 139648580960286) (lf 1425566) (lf 1425566)) (node (lf 1098981675520925874) (lf 9372026969911710318676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1135030266232520860) (lf 7305757404690416893960) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816747) (lf 8707800054874742849596) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521691) (lf 6641530511643681980440) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472891) (lf 720652914179440652) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214430625952) (lf 8781442889593360089100) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023611969)) (node (node (lf 123705863954589) (lf 9150620972045170425880) (lf 123705863954589) (lf 123705863954589)) (node (lf 14228717700) (lf 806241101328810020) (lf 14228717700) (lf 14228717700)) (node (lf 139104396091627) (lf 8191291202118238208026) (lf 139104396091627) (lf 139104396091627)) (lf 3326241))) (node (node (node (lf 2483134469) (lf 3309953) (lf 2483134469) (lf 2483134469)) (node (lf 499725) (lf 8412670162993851039802) (lf 499725) (lf 499725)) (node (lf 6510256153) (lf 6051162634893771505672) (lf 6510256153) (lf 6510256153)) (node (lf 1859763) (lf 8117504231320823922724) (lf 1859763) (lf 1859763))) (node (node (lf 2080579607) (lf 105565599039546) (lf 2080579607) (lf 2080579607)) (node (lf 1368215) (lf 9150621011627589025888) (lf 1368215) (lf 1368215)) (node (lf 140202833862875) (lf 8781587002582412951560) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768221) (lf 8781587036667273412678) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521223397517) (lf 7084306412609045069848) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341883) (lf 990868890009886732) (lf 8523341883) (lf 8523341883)) (node (lf 16443613413) (lf 8191291194421656813580) (lf 16443613413) (lf 16443613413)) (lf 141304358772929)) (node (node (lf 811043) (lf 8855301932278463594524) (lf 811043) (lf 811043)) (node (lf 14027399367) (lf 936847140595564592) (lf 14027399367) (lf 14027399367)) (node (lf 110620845065368920025317422) (lf 7305649331493499338784) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567662002214) (lf 9150666030031676768320) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14967087323) (lf 8117261021547782684680) (lf 14967087323) (lf 14967087323)) (node (lf 16443547829) (lf 8707709976285125509168) (lf 16443547829) (lf 16443547829))) (node (node (lf 204809) (lf 15436677222) (lf 204809) (lf 204809)) (node (lf 12416524441) (lf 9372063008604333998182) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051105) (lf 7305604284502109274124) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131196) (lf 8707863116264642429008) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52229017165851) (lf 8265006119719660945432) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862567457) (lf 1153057303689166860) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108012517094375590) (lf 6936696432321592819738) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3318163)) (node (node (lf 810740302977712260) (lf 8264898036627138740254) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449862223) (lf 999902483382517820) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 7674692299359418548256) (lf 1974385) (lf 1974385)) (lf 3260753))) (node (node (node (lf 756688309476966532) (lf 98966515908636) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131953275027624) (lf 1117018065336205412) (lf 131953275027624) (lf 131953275027624)) (node (lf 12839366271999406669852) (lf 6936714436824497684488) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140754200477940) (lf 8781641067768174051376) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575931) (lf 1112497968739041288) (lf 4362575931) (lf 4362575931)) (node (lf 70925010214945) (lf 9445453618654073847820) (lf 70925010214945) (lf 70925010214945)) (lf 141304358756543)) (node (node (lf 18144022470681) (lf 9298113859841822457880) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197695665) (lf 1112485875721568288) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361844068057128) (lf 8707655920994969059354) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3195157)) (node (node (lf 1384489) (lf 1117002670025932840) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 1153057307581481030) (lf 14698586323) (lf 14698586323)) (node (lf 8657969201) (lf 9445669802431304302624) (lf 8657969201) (lf 8657969201)) (lf 3277151)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 385059) (lf 8855446057362144362542) (lf 385059) (lf 385059)) (node (lf 122609976533143) (lf 1112518865231642718) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 7674692301558441803812) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 9150593984532266614870) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701915) (lf 8707709954294892953608) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846119099) (lf 8707854098070271393852) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 7895909108658213191704) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472885) (lf 806241099718197260) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 8117414146134136815628) (lf 15369789603) (lf 15369789603)) (lf 70926889525345)) (node (node (lf 106113677893785) (lf 9298275989428408090648) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 936847139790258212) (lf 1630279) (lf 1630279)) (node (lf 131957302051044) (lf 8191345245313766752282) (lf 131957302051044) (lf 131957302051044)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 17046683715) (lf 11074117765) (lf 11074117765)) (node (lf 3288637453) (lf 8855392024062220468288) (lf 3288637453) (lf 3288637453)) (node (lf 1549291054145634328) (lf 7674476113383164837896) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389599349) (lf 9445669804630327558180) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893319) (lf 136351925076026) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 9372026976508780085344) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 8781641045777941495816) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 8781641079862801956934) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 8264898033328603856920) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 999876089398845452) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 8191345237617185357836) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224555201)) (node (node (lf 1017911383462019235) (lf 8265105201110486532124) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 114362699792520) (lf 1112510066051481648) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192090799) (lf 8707601881097975398432) (lf 132507192090799) (lf 132507192090799)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 98966247473176) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 9372062987713613070400) (lf 16040452263) (lf 16040452263)) (node (lf 14967070931) (lf 9445426594857286320136) (lf 14967070931) (lf 14967070931)) (node (lf 1040503) (lf 8117459201921619902512) (lf 1040503) (lf 1040503))) (node (node (lf 828750302635278472) (lf 17047289982) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 135805658841139) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 8707556834106585333772) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872510601273245884) (lf 9445795929609149972560) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122606352326811) (lf 963880281621315608) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268288176160) (lf 806241100657721370) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6913040425) (lf 8707583863400931000346) (lf 6913040425) (lf 6913040425)) (lf 3211529)) (node (node (lf 1026919682161262724) (lf 9150368779262130241576) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 184725470322766) (lf 1153024870713393212) (lf 184725470322766) (lf 184725470322766)) (node (lf 8657969263) (lf 8781496943784004911136) (lf 8657969263) (lf 8657969263)) (lf 3227993))) (node (node (node (lf 900812294652502150) (lf 116558702215196) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 434227) (lf 1144040762612105318) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 8191093033839028895752) (lf 123709890978005) (lf 123709890978005)) (node (lf 140754200477880) (lf 9445732861622180626480) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 102815008776339) (lf 138553498501216) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124061) (lf 999897532694511624) (lf 4094124061) (lf 4094124061)) (node (lf 141302345490641) (lf 7674584201973245181964) (lf 141302345490641) (lf 141302345490641)) (lf 9445881518900173848766)) (node (node (lf 53328528793625) (lf 8855401009271242670104) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933595545776) (lf 936847139521822752) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 909419) (lf 7674692296060883664922) (lf 909419) (lf 909419)) (lf 3277079)) (node (node (lf 2751766537) (lf 8265096200508301541416) (lf 2751766537) (lf 2751766537)) (node (lf 14698569875) (lf 1112511167710609488) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107217) (lf 9445723845626832846880) (lf 132507192107217) (lf 132507192107217)) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1342130966965370914) (lf 8855301945472603127860) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1108007568553853078) (lf 1153057309192093790) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056439) (lf 8781496945983028166692) (lf 2056439) (lf 2056439))) (node (node (lf 5704491033) (lf 126455112319016) (lf 5704491033) (lf 5704491033)) (node (lf 1515671) (lf 9150621006130030886998) (lf 1515671) (lf 1515671)) (node (lf 69825364451415) (lf 8117459179931387346952) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889492541) (lf 8781650081564498575420) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6241394717) (lf 9150287705672744402968) (lf 6241394717) (lf 6241394717)) (node (lf 9298023808194401697948) (lf 891789696731340812) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1053968771944571042) (lf 9445579719443640451084) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926620958785)) (node (node (lf 864779649745649816) (lf 900812294920142876) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 127008023060679) (lf 1062947929356861476) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 8707863086577828479002) (lf 1957999) (lf 1957999)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 123158724870211) (lf 1543577607) (lf 1543577607)) (node (lf 7315267597) (lf 8486466149786613104704) (lf 7315267597) (lf 7315267597)) (node (lf 1794139) (lf 8781280757807751200776) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 9445723847825856102436) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546503) (lf 123158187999296) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 8855473108646722584676) (lf 8120639513) (lf 8120639513)) (node (lf 1008928926708973726) (lf 9445732839631948070920) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224653533) (lf 9445732873716808532038) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719763613) (lf 9150341748868272947224) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325087) (lf 1062947927746248716) (lf 12819325087) (lf 12819325087)) (node (lf 7449927751) (lf 8707863078881247084556) (lf 7449927751) (lf 7449927751)) (lf 9482770506747171700960)) (node (node (lf 55528894308389) (lf 9150666010240467468316) (lf 55528894308389) (lf 55528894308389)) (node (lf 1486246157188972610) (lf 1062947930162167856) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 131407411994799) (lf 7305703374689027883040) (lf 131407411994799) (lf 131407411994799)) (lf 3195211))) (node (node (node (lf 1188972292462395396) (lf 116558433779736) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362477609) (lf 1080981571735781462) (lf 4362477609) (lf 4362477609)) (node (lf 16846119067) (lf 7305631303900850290696) (lf 16846119067) (lf 16846119067)) (node (lf 2089207) (lf 9445624775231123537968) (lf 2089207) (lf 2089207))) (node (node (lf 828750302635278472) (lf 131955623329876) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105016045559963) (lf 1112473779482869768) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838173) (lf 6493974566855176880140) (lf 8657838173) (lf 8657838173)) (node (lf 70927023595583) (lf 9445732885811436437596) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 122608365609119) (lf 1080973871933161496) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197744817) (lf 1112503467505221658) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121098341) (lf 7674584209669826576410) (lf 8121098341) (lf 8121098341)) (lf 3326217)) (node (node (lf 11745435815) (lf 7822257249148155150376) (lf 11745435815) (lf 11745435815)) (node (lf 132506252353737) (lf 990900781685899334) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202545) (lf 8191246169420499304480) (lf 70926084202545) (lf 70926084202545)) (lf 3195229))) (node (node (node (lf 10470137988) (lf 136349911810076) (lf 10470137988) (lf 10470137988)) (node (lf 1466531) (lf 8265105231896812109908) (lf 1466531) (lf 1466531)) (node (lf 121510733455517) (lf 6936768480020026228744) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833451) (lf 7674737350748855124028) (lf 8523833451) (lf 8523833451))) (node (node (lf 981871590655615122) (lf 136354877866086) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311925) (lf 1071955126732570632) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890896033) (lf 8781388846397831544844) (lf 123709890896033) (lf 123709890896033)) (lf 70927023841393)) (node (node (lf 53330676293657) (lf 8486511163792654336024) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 999897534305124384) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943843) (lf 8781496940485470027802) (lf 16040943843) (lf 16040943843)) (lf 3277083)) (node (node (lf 92919941079177) (lf 8486466136592473571368) (lf 92919941079177) (lf 92919941079177)) (node (lf 696403) (lf 1112519963803762768) (lf 696403) (lf 696403)) (node (lf 132507191877809) (lf 8781713116566119088160) (lf 132507191877809) (lf 132507191877809)) (lf 3309929)))) (node (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 892977) (lf 9150666023434607001652) (lf 892977) (lf 892977)) (node (lf 8120967255) (lf 1153052358504087662) (lf 8120967255) (lf 8120967255)) (node (lf 2056419) (lf 8191246171619522560036) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645553180690) (lf 139649252048936) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1466519) (lf 9372026971011221946454) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 9445624753240890982408) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419804) (lf 9445804925813288452156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4093878285) (lf 8264852997332330070040) (lf 4093878285) (lf 4093878285)) (node (lf 4362592303) (lf 936825693676134412) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 8707754992490189996044) (lf 7315693605) (lf 7315693605)) (lf 116061638501487749844697152)) (node (node (lf 1008911880453079192) (lf 6862999529118679597084) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117661167575174) (lf 846775148047990832) (lf 117661167575174) (lf 117661167575174)) (node (lf 69826572574767) (lf 9445795899922336022554) (lf 69826572574767) (lf 69826572574767)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 1144037459110920259) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 9150593972437638709312) (lf 1433647) (lf 1433647)) (node (lf 6376087635) (lf 6493947543058389352456) (lf 6376087635) (lf 6376087635)) (node (lf 16980549861) (lf 7305757426680649449520) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 9150666050922397696102) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 5903651734897633214476) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 8191345275000580702288) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282853224602) (lf 900818891721572376) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 1071955127001006092) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526567) (lf 9445795892225754628108) (lf 131407143526567) (lf 131407143526567)) (lf 9482770504547611443392)) (node (node (lf 125906229436579) (lf 9372062967922403770396) (lf 125906229436579) (lf 125906229436579)) (node (lf 6376005711) (lf 1153057306105086000) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317913796782) (lf 8707655924293503942688) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3342667))) (node (node (node (lf 110511187370119) (lf 131951596797976) (lf 110511187370119) (lf 110511187370119)) (node (lf 132504104607919) (lf 1080987069293920352) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332555767837) (lf 8707583853505326350344) (lf 53332555767837) (lf 53332555767837)) (node (lf 991349) (lf 8781587024572645507120) (lf 991349) (lf 991349))) (node (node (lf 10404224882845128286226) (lf 126458199326806) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 806241099449761800) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313249) (lf 8117288045344570212364) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634616894) (lf 8781713150650979549278) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966579351) (lf 8265096191712208519192) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 1112511164086730778) (lf 106115557105825) (lf 106115557105825)) (node (lf 1621361844068073572) (lf 7305703371390492999706) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3260685)) (node (node (lf 11745419399) (lf 963880282695057448) (lf 11745419399) (lf 11745419399)) (node (lf 16107962577) (lf 1112518863621029958) (lf 16107962577) (lf 16107962577)) (node (lf 7584194609) (lf 8117504229121800667168) (lf 7584194609) (lf 7584194609)) (lf 3342685))) (node (node (node (lf 11745353863) (lf 123155906297886) (lf 11745353863) (lf 11745353863)) (node (lf 93091568025198314593337380) (lf 8855446078252865290324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218653) (lf 8191147077034557440008) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 8781541995173441486908) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 806229005090111500) (lf 8389107765) (lf 8389107765)) (node (lf 1013431976714698912) (lf 7674638245168773726220) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023808609)) (node (node (lf 10625756967207516225564) (lf 8486529178191163850776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15369674953) (lf 1071955128343183392) (lf 15369674953) (lf 15369674953)) (node (lf 7584194661) (lf 8707755000186771390490) (lf 7584194661) (lf 7584194661)) (lf 3211553)) (node (node (lf 101716168319113) (lf 9150593959243499175976) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832804051) (lf 1112511168515915868) (lf 14832804051) (lf 14832804051)) (node (lf 141303419117745) (lf 7305703376888051138596) (lf 141303419117745) (lf 141303419117745)) (lf 3211631))))) (node (node (node (node (node (lf 286727) (lf 3359091) (lf 286727) (lf 286727)) (node (lf 828755251310133384) (lf 9150620980841263448104) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6376054807) (lf 1153042462899437660) (lf 6376054807) (lf 6376054807)) (node (lf 1153054011597390000) (lf 8781442902787499622436) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 11678236806) (lf 98967321215016) (lf 11678236806) (lf 11678236806)) (node (lf 1098979476296319140) (lf 9372081013107238862932) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135028616763703452) (lf 7674692286165279014920) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816731) (lf 8781587031169715273788) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378253) (lf 6862891440528599253016) (lf 1946378253) (lf 1946378253)) (node (lf 103916399665309) (lf 1112477078286237708) (lf 103916399665309) (lf 103916399665309)) (node (lf 106993846205060452603936802) (lf 9445525676248111906828) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70926889590897)) (node (node (lf 106113677910169) (lf 9150666008041444212760) (lf 106113677910169) (lf 106113677910169)) (node (lf 15302459524) (lf 1112485875990003748) (lf 15302459524) (lf 15302459524)) (node (lf 139104127639781) (lf 8707800036183045177370) (lf 139104127639781) (lf 139104127639781)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (node (lf 892989) (lf 9150539925943575281722) (lf 892989) (lf 892989)) (node (lf 8120868889) (lf 6493884492663606050824) (lf 8120868889) (lf 8120868889)) (node (lf 1728691) (lf 8191291207615796346916) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 116560715481146) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2023591) (lf 9298194964217533874272) (lf 2023591) (lf 2023591)) (node (lf 123710025195679) (lf 9445669789237164769288) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768189) (lf 9445669823322025230406) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 103914654638235) (lf 900812294651707416) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523341871) (lf 990890333708189708) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079461) (lf 8707800028486463782924) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841)) (node (node (lf 11208532131) (lf 1035937875927810076) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 936845487502917680) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332567638062) (lf 7674584212968361459744) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3162439))) (node (node (node (lf 1237127) (lf 86871619387416) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 9298239982621621616704) (lf 11879702695) (lf 11879702695)) (node (lf 14832853203) (lf 8191047997842755108872) (lf 14832853203) (lf 14832853203)) (node (lf 16443416757) (lf 8781496952580097933360) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214797321) (lf 16107765872) (lf 2214797321) (lf 2214797321)) (node (lf 16711622825) (lf 9298276037806919712880) (lf 16711622825) (lf 16711622825)) (node (lf 6510338129) (lf 7674539165976971395084) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345000124) (lf 8781650092559614853200) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521357615255) (lf 8855301930079440338968) (lf 88521357615255) (lf 88521357615255)) (node (lf 70922862469153) (lf 806232304564568090) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108016365720617126) (lf 7305631313796454940698) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3547567)) (node (node (lf 1026919682362613922) (lf 8265006123018195828766) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1712209) (lf 1112511166368432188) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 8117414157129253093408) (lf 7584211053) (lf 7584211053)) (lf 3293521))) (node (node (node (lf 900803497552822404) (lf 102265050841116) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131954281685166) (lf 1080990367828803686) (lf 131954281685166) (lf 131954281685166)) (node (lf 12839492374438441861148) (lf 7305649318299359805448) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284664) (lf 9445723854422925869104) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124085) (lf 936847137911209992) (lf 4094124085) (lf 4094124085)) (node (lf 123710025212113) (lf 6493992581253686394892) (lf 123710025212113) (lf 123710025212113)) (lf 9445881521099734106334)) (node (node (lf 35736342749213) (lf 9371900836136794882072) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695649) (lf 1112492472791433248) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 8781442897289941483546) (lf 1925227) (lf 1925227)) (lf 3227925)) (node (node (lf 2751782921) (lf 1135017068535447592) (lf 2751782921) (lf 2751782921)) (node (lf 14295916691) (lf 990906279244038224) (lf 14295916691) (lf 14295916691)) (node (lf 7583965233) (lf 8191345248612301635616) (lf 7583965233) (lf 7583965233)) (lf 3293535)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 483375) (lf 9150593962542034059310) (lf 483375) (lf 483375)) (node (lf 1108007568553951430) (lf 1071978769118249054) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007267) (lf 8117414159328276348964) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 117659019165736) (lf 14161207443) (lf 14161207443)) (node (lf 1515699) (lf 9371954913417183887446) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 8781496930589865377800) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 8781641074365243818044) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569883) (lf 8264843990133075312664) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 1112485874379390988) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 8191201122429109239820) (lf 15772475619) (lf 15772475619)) (lf 70926889525313)) (node (node (lf 123705863938201) (lf 9372062965723380514840) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504854511682) (lf 1112503468176310308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554573168874) (lf 8707854079378573721626) (lf 138554573168874) (lf 138554573168874)) (lf 3522869))) (node (node (node (lf 1155205) (lf 1008889885857701912) (lf 1155205) (lf 1155205)) (node (lf 7315267621) (lf 9298113881832055013440) (lf 7315267621) (lf 7315267621)) (node (lf 1549304248285167640) (lf 8117197971152999383048) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8389566549) (lf 8191345250811324891172) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 138550948364346) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 9298276029010826690656) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612319) (lf 9445723832432693313544) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719085) (lf 9445723866517553774662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730843) (lf 8412471985918548705304) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575583) (lf 999897532962947084) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 8707854071681992327180) (lf 1892455) (lf 1892455)) (lf 141303956250849)) (node (node (lf 1351717) (lf 8486511165991677591580) (lf 1351717) (lf 1351717)) (node (lf 745551) (lf 999897535378866224) (lf 745551) (lf 745551)) (node (lf 132507192058031) (lf 8781388857392947822624) (lf 132507192058031) (lf 132507192058031)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (node (lf 16040583343) (lf 1080980472224153684) (lf 16040583343) (lf 16040583343)) (node (lf 16846151899) (lf 6051252706886319079432) (lf 16846151899) (lf 16846151899)) (node (lf 974951) (lf 8191246178216592326704) (lf 974951) (lf 974951))) (node (node (lf 87971199107208) (lf 117661971955796) (lf 87971199107208) (lf 87971199107208)) (node (lf 4094124059) (lf 806221308240166920) (lf 4094124059) (lf 4094124059)) (node (lf 53332689952801) (lf 8781343810401557757964) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 9445804936808404729936) (lf 2089087) (lf 2089087))) (node (node (lf 10805829783) (lf 1008916277895102488) (lf 10805829783) (lf 10805829783)) (node (lf 96718788228420168508112928) (lf 1112485875318915098) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8121098343) (lf 8781370839695903424538) (lf 8121098343) (lf 8121098343)) (lf 3227913)) (node (node (lf 1026919682362613892) (lf 9297942731852075089960) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1513271053890756686) (lf 1153057306910392380) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211025) (lf 9445579730438756728864) (lf 7584211025) (lf 7584211025)) (lf 3277145))) (node (node (node (lf 900812294652502148) (lf 117658213859356) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 483379) (lf 1117024662405972080) (lf 483379) (lf 483379)) (node (lf 139103322218715) (lf 8707601867903835865096) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849851) (lf 8781713125362212110384) (lf 8523849851) (lf 8523849851))) (node (node (lf 120407194820755) (lf 139653010145376) (lf 120407194820755) (lf 120407194820755)) (node (lf 8389107771) (lf 1112511162878771208) (lf 8389107771) (lf 8389107771)) (node (lf 123710025113761) (lf 8117306059743079727116) (lf 123710025113761) (lf 123710025113761)) (lf 9408965512754617893054)) (node (node (lf 53330676293663) (lf 9150548914451132366872) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545760) (lf 1112503467907874848) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 8117414153830718210074) (lf 16040960235) (lf 16040960235)) (lf 3162395)) (node (node (lf 3288670217) (lf 8486457129393218813992) (lf 3288670217) (lf 3288670217)) (node (lf 981902380739747986) (lf 1062963873282097232) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192107185) (lf 8707863089876363362336) (lf 132507192107185) (lf 132507192107185)) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 401445) (lf 8855392017465150701620) (lf 401445) (lf 401445)) (node (lf 6510272597) (lf 1071986465699643500) (lf 6510272597) (lf 6510272597)) (node (lf 2023651) (lf 9445579732637779984420) (lf 2023651) (lf 2023651))) (node (node (lf 5704687641) (lf 131952670539816) (lf 5704687641) (lf 5704687641)) (node (lf 2023609) (lf 9298194958719975735382) (lf 2023609) (lf 2023609)) (node (lf 52232909938719) (lf 8191246156226359771144) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889361469) (lf 9445732868219250393148) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537319477261) (lf 9371648634557661675544) (lf 33537319477261) (lf 33537319477261)) (node (lf 1135012671898730652) (lf 891811141905858572) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 7674737324360576057356) (lf 1876069) (lf 1876069)) (lf 70926084087873)) (node (node (lf 1008894837821505688) (lf 8486258964412544385052) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 118210990497927) (lf 1071955128611618852) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129856929895) (lf 8781650062872800903194) (lf 62129856929895) (lf 62129856929895)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 131954818023491) (lf 2617319431) (lf 2617319431)) (node (lf 4093943821) (lf 8855401031261475225664) (lf 4093943821) (lf 4093943821)) (node (lf 6376104027) (lf 9445363544462503018504) (lf 6376104027) (lf 6376104027)) (node (lf 16712114405) (lf 8707863092075386617892) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429708439) (lf 126456722931776) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 9150621013826612281444) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 8781713103371979554824) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224653501) (lf 8781713137456840015942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 9371702677753190219800) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325179) (lf 1062926485860220940) (lf 17114325179) (lf 17114325179)) (node (lf 7449927719) (lf 8781650055176219508748) (lf 7449927719) (lf 7449927719)) (lf 9482770506747171700928)) (node (node (lf 6778429477) (lf 9298239962830412316700) (lf 6778429477) (lf 6778429477)) (node (lf 1925339) (lf 1112518862144634928) (lf 1925339) (lf 1925339)) (node (lf 140203773485231) (lf 7674638256163890004000) (lf 140203773485231) (lf 140203773485231)) (lf 3244363))) (node (node (node (lf 9740061028098481635332) (lf 117657945423896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583834161) (lf 1117010368754810966) (lf 7583834161) (lf 7583834161)) (node (lf 9224371956933029675162) (lf 7674566185375712411656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 8117504237917893689392) (lf 2023655) (lf 2023655))) (node (node (lf 101165808427144) (lf 136353669906516) (lf 101165808427144) (lf 101165808427144)) (node (lf 138001394393243) (lf 806232303356608520) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510321697) (lf 6936696424625011425292) (lf 6510321697) (lf 6510321697)) (node (lf 69827243663455) (lf 8781713149551467921500) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10671579287) (lf 1117002668952191000) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 990890334647713818) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584129065) (lf 8117306067439661121562) (lf 7584129065) (lf 7584129065)) (lf 3178765)) (node (node (lf 15503532199) (lf 8855274917277769089064) (lf 15503532199) (lf 15503532199)) (node (lf 131956429430984) (lf 1112510067527876678) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 8707755003485306273824) (lf 62129856716849) (lf 62129856716849)) (lf 3244381))) (node (node (node (lf 10470137988) (lf 138548935098396) (lf 10470137988) (lf 10470137988)) (node (lf 1466515) (lf 8412679184486756958292) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 7305703361494888349704) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523833435) (lf 8117459208518689669180) (lf 8523833435) (lf 8523833435))) (node (node (lf 981886983952629915) (lf 136355548954736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362575901) (lf 1112519958971924488) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474209) (lf 9445471633052583362572) (lf 141302345474209) (lf 141302345474209)) (lf 70927023841377)) (node (node (lf 10625612834976808796184) (lf 8855446045267516456984) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 581699) (lf 1112511164489383968) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 7674737332057157451802) (lf 16846282987) (lf 16846282987)) (lf 3293467)) (node (node (lf 97318121824393) (lf 9150548923247225389096) (lf 97318121824393) (lf 97318121824393)) (node (lf 7852499029) (lf 1153035865829670992) (lf 7852499029) (lf 7852499029)) (node (lf 141303419347153) (lf 9445795903220870905888) (lf 141303419347153) (lf 141303419347153)) (lf 3178861)))) (node (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 499749) (lf 9298239976024551850036) (lf 499749) (lf 499749)) (node (lf 6510272537) (lf 1153057310265835630) (lf 6510272537) (lf 6510272537)) (node (lf 2056403) (lf 8707755005684329529380) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645284696068) (lf 102266661453876) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1564839) (lf 9372062999808240975958) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 8117504215927661133832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 8117504250012521594950) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6241361933) (lf 8855148807692109463576) (lf 6241361933) (lf 6241361933)) (node (lf 8523358271) (lf 936847138179645452) (lf 8523358271) (lf 8523358271)) (node (lf 15906676963) (lf 8781541968785162420236) (lf 15906676963) (lf 15906676963)) (lf 141304359002361)) (node (node (lf 1008911880453062808) (lf 9297969746852769595420) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 126457260597382) (lf 1112492473865175088) (lf 126457260597382) (lf 126457260597382)) (node (lf 69826438324327) (lf 9445804907121590779930) (lf 69826438324327) (lf 69826438324327)) (lf 3350935))) (node (node (node (lf 1122439) (lf 1144046255204073539) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 9298167925027583557696) (lf 7449485359) (lf 7449485359)) (node (lf 8255168603) (lf 6936669400828223897608) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 7674692308155511570480) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910025) (lf 139650862661696) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 9298240003512342544486) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 6051225687487578062860) (lf 6510338141) (lf 6510338141)) (node (lf 139104664395965) (lf 8707854109065387671632) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873420) (lf 7084387477402337886232) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 1071933685114978316) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 9445804899425009385484) (lf 127008828350631) (lf 127008828350631)) (lf 9482761497348356702400)) (node (node (lf 125906229469349) (lf 9372080982320913285148) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 936852088599216188) (lf 7449747535) (lf 7449747535)) (node (lf 1144046262788374702) (lf 8781442900588476366880) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3178833))) (node (node (node (lf 92919001325701) (lf 136349643374616) (lf 92919001325701) (lf 92919001325701)) (node (lf 132504104607913) (lf 1117015866312949856) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725987057693) (lf 8781370829800298774536) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056889) (lf 9445669811227397324848) (lf 1056889) (lf 1056889))) (node (node (lf 10404368998033204142098) (lf 131955757547606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 1112485874110955528) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 8191075021639542636556) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985951) (lf 9445795937305731367006) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14966841503) (lf 8412670144302153367576) (lf 14966841503) (lf 14966841503)) (node (lf 141300197728433) (lf 1071955127940530202) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621357445350457384) (lf 7674638252865355120666) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3293453)) (node (node (lf 15503581351) (lf 1026930677478359080) (lf 15503581351) (lf 15503581351)) (node (lf 1728595) (lf 1071965574978715718) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 8191291205416773091360) (lf 70926084186193) (lf 70926084186193)) (lf 3162463))) (node (node (node (lf 11678236806) (lf 125354929586206) (lf 11678236806) (lf 11678236806)) (node (lf 103916265447589) (lf 9150593983432754987092) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053717661) (lf 8707655911099364409352) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 9445624781828193304636) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830107) (lf 139654620758136) (lf 2214830107) (lf 2214830107)) (node (lf 8389107741) (lf 1112473779751305228) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564941984) (lf 8117360102938608271372) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808577)) (node (node (lf 10625756967207516225560) (lf 8855464059666025971736) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14295834757) (lf 1112519960582537248) (lf 14295834757) (lf 14295834757)) (node (lf 8389501029) (lf 8781541976481743814682) (lf 8389501029) (lf 8389501029)) (lf 3244321)) (node (node (lf 101716705222793) (lf 8486529186987256873000) (lf 101716705222793) (lf 101716705222793)) (node (lf 16443482325) (lf 1062970470351863900) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011731837136) (lf 7674638258362913259556) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p37264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d4687506b8e9a414e40a87589e3b13bc0a983dd010a020482985b1008e3c72834c0c720cf033c42e5065803e415a831c031070d41862228482a0bf0afc0cf505d81ea416e00a8080a0b31a1c3754f1d889a3f5478e471d8cbe1c7282bc0c700a53fa60ad8fe8a0ab22fc45a86fd1175414e04285b1096d414626e84668edf1dbc04d88130ec5401e27886e31fb2401a827c3e30c5141360f78f0090132024304504b818e2142824c5b70771411e4018750a08b0fe4232504381563e6a820c0c700b140fe0a2903d89963be281dc0c3003e026a81cc0c3030140de23290358faa1f02819c3f1071540c6201842ca05f13b47c3502d8116015c815c09b20531d343b2c8150ec9409e0198054a04b0eac7cb502385420daa810c3ff07fa402280fc0c30eba3f740c0501d80620e2a80dc48107fe40661fe900aa02f030c04d44138966196405b84128ecf203c3b350158116038249dc93b05d624fa809c1d504a140460f78fdb818a016600f8058934b3efc25a808107c63f6a16dc27305b50d9648983651349403e3b788130ef53e162228f84a01b1f243c2c79f0f09402e80483b89eeb19647ba50098aee15d4314500782a63eba802c00f002e0722801d0011d4a0f147505001877e0ef47594fff8182007c04580989ffb13d41ec4faf89e23eba7fdc3ab07b11a0e34182da9ff3009c03b4ff78996031c0c04ff5824a01da7f9c4c308cd3fc600780789fdf13e47c34fed89f20f727f5c0fd00f53fa60408fe7801e01da7f2c4ed07b93f8e3cf87609fc303fc1d78f789fbf00fc0414fdd90061e023eac8150fa93f6e02384129fb312e47ebc44d1fab19642094fd389c20f4a7e8c445096d3f3e11e80849f9711143718fca9f9b11147e5c4e9096d3f2627283d29f8f137c1e94fc5807e02027e1c45101e91f663ec88030f8a0f4a7e0c13300ed3efe32c865509753ef632c865509653eee14d86250a853ee609a819e9f6f092c0414fb5803a01527bdc1011ef63e723bac8030ee93ece0a9815b1a953ec62f985be9f5f1b8c25b435786ae0d9c1554fad84ee09d400d4fab89a613846f34fa98196019a7d3c4d31a593e9639f85b10e713e8e0a984b49f431f243ee83cb075e11927cfcf9f1f42131c2698ed49f433e7c76184bf1d913e7e26484df09aa3af27cec023022201ca7cdc06900ce0b140684f99829e05441554f9780560e1a7cac4db07a51fee3f487fa9f2700c41c44f91858a03527c7c3b709693e3605984109eab195419b8f548dd719543754f8b858e08222cec66f0c9a1bd42ce86da9f1309c415d82849f0f17c41ee4f8589d612123dec7bd07693e0e1e58f818ec21e7c3e4474f901e1d3a796c6531e5919b6329866c8ff320543fc4f7f81560342169c26f01b60b4a40fc26f05a5207640f881c9efb0a841b94f7b8eae204c3b78f798116037a7bbcef30ead3dd61f184129ee7008c0394f718fbe204c3df47a38f461e9440d4799903e1e627b7c1d70a89199e32986668cd3194c3344f6d8c7a16243614f6b867616f23c7c12119911d1e3a3878e9ed3195433e86e69ecf09c418682b70c820a127abc6571ead3d96139868905bd3d8e31e86c6851309c41444f61821632f27afc1791ebb1d6440a877c9eb718743614f598e8e1e8a403c6530c760af433347498e92201c3044f578a1215123c6c8190f193d5634486ea8f231d243c8828c9ea7077c2d785469ea318841554f4f8c8a0a1a0e0c27303810a1e13882869e9b08847a5c2231a05070634481c09e9338141148ce69e8f19f43744f458152034a0f1c1a703c51da640187688d9b112c07a428384e20a0a364c6cd0c1a1b227a1c2730d060b727a0c659015e0f8c20846378ca618dc4b44f3f8c3a14b216cc27305b13cee3298f3a9e7b18fc3654f218ca63c821bac65703b614442a140d78c1a187c20040cf81ae0a54067437186ea0a441b84f3b858e18e43354f3994822ab43898ab09e6f0a4414f82069e6b291456386f915913cce0998f31805e01da3fac2c504110d96160818701a90d561b2835505551d163a287f49e5f00b403c4f2d858619b23c5c02f070d0916122828d0f1620443ca4f298ca63ca2795c02f00f13ca6163866c9e4b3c9415086ec9e4f0afc162819c9e4b1954208861f0dcd082e0eb8546840b0814149820a92d30b1c335496392d2258c4b7841712f13c8e164866c9e430b243354f1f9e3e27dc4fe841713e13c7e78f89f3083227b278fc41d084627aa4b4c95b12d210644ae495b883a108c4ad4967931e25cc20c89669e3b13bc25c4f1b83be14242a14f198c6e199278bc081010601a403380b706720b14777436f856e0dba78ac75d1e27200c3ec4f118ade3c4400981ad0a8a14a42dd838b0b161a1c31f83e50c513c460ed81d90b793c3e31e86289e1b00840f680548f131d143c44f0b8ade0ee2784c5fb07b93c1e22686289e0b17b42b7858c8f0f20543c34f0388a20ee2780c03900a919a631a86689dff20644044efd90261e9a77dc1fb00d13be606081789def17b41ed4ef1867a19f47784ef581920aaa779c8130edd3bc632a84ab0e461baa777c65703ae0aaa0e0c33705bd06ee0dd81c1003528265048abd0aae281a504c5490a9a2822776c1d70a85257e2118429083a257c53b8eeb815e1042774c64f0ca22a52773c04d07453b9615782e30691) (ReplayFast.packedGroup 6 0x2f04899838aa24f197c2648a8ca1d7400c3148573077101be8758c871a1601bc74091272182321c71f81ef2272081485f811f1329449e8a19126a28f1e543f051279d02430473a8039218e3a1c2b791270771431e1bb90bf218e0f0c29a827d0f5243b62b6879480df342c875806f21d945162c685910d6a1812037c06f2287012c4048083073e0e747db8153029e091c2a191418c46104289fcf570b79439e2e6865f0e3101be73a8c87218244e470681ed21ce3a1c2b7806f077144f6102888aa27700640e451398a52418a875c3ad1a1643ac8765137845a383289ac149010d44ce28f852506fa400c24391038b0e0ee2875d0c1177e2f0487585290062440c1c5513188a618a2897c6bb225b400c1dc406f80de11141e08e82a2570ccc3415129a17e431c2b6876ca067112c84e814901ea12f400890330859449e2b788110bde092c83a8153029216f42df85450d0e188c22b50e780720f0c29a90e6a24b050c891c1071ef11d6601c801d023e1d62037c039003a42440378390a24341ac03950f9806243e288fc7e1093d447620288c0a1bf00ac86f511b9016019288cc6af0c51445e35a858aa22b0e9c2948f96a2270ae43238284a22300c4294838aa21f1cfc39e910d8cfa1bba885c6810c51442619b86890ddd441e2848542a20b020402382aaa207012c7db80830102091c0a9814f1f3207e40e48375074644061f18410a1ff15bc2f7858ca1d3009c03c50bf9e5642fa871c4410f7a1de406f50bf9a1643ac8608d0b01fa00c429490e321d20e2c743821b217e38fc01f81fb00ca071c87dc6471f1142fe7408031218214a41c583f10ada43ec4048143217e054c0a48e831ada435c87ecfbb0fa543ee01890c121f314a484c50f7886e119277ac0cb1de9435e21b90d6a1eb3f8c03950e98ade14a42c685ef21d9438e87490e2a1e7127c878c7e50f5943be29285910c7e0e2a876c21b1c7d06ce2b181b30ab91b1e31f86c6a1d7088470650e9977e2f042b985710442383401890a90a5218a41fe838aa1cf3ed413e90e59dfa1d2a871c0310a52164423f838aa1c30f9c04950df874e0114033478d8f1a026c04c863304d9437637184b2a1b7022c08580dea1b302c405a801aa1af12fc23250d58c8614b2869c04500354346049801aa19f0e140338f41073943363a58efd0721432e21690c98f9a1f5a863c43b086e35b482e8e82a18b1f4c23250c38f4e0192860ce851e56342a85fc3c502a63a0a85ec3b70b7542ee3778736a173187c7ea50b784920b6a85ac1a7003542ce1b485f304d142c6291852b0c513ebe2288fae9eb33d6430450af8192202a856c8050b493eee779843b1f76037a800c28d10413eee005876c9e4b0fe42354f178a6a09f2772c27d12b71694412c8050f5d206601481fb00c9205600e80729027012c7db4811849602123d1c7a30d41203e0258086901b1a2419b82da901707dc0ff82aa9013012c0404803806207223f9c40307211fc601f8f168ec30eec3b047ef87760f323f6c2171e991ee632a8f248dbb10a44ad46db8c9a1b721c9c64d0db50e3e1bb838e84fb0ddc1c9426d84da09f21c8c37707211e9618d8ee48d0709cc34147898f120eec800479d8f4a1e723cfc8110f710a36408828c8ef31e7c3bc476b8f3e1daa3dbc8150f6d1e5640a8794801b205400647e990322022283c7e90a0d1f7e3f48824814f200c05347cf90061f3a3dac80f0f691d0e40787428fa3203c3f947cd901e1f323d5c80f0f551db6409876c8f77204c3ef4609901a18223dcc80b0c11141e3f885068f6f1fb428347b58fde141a221c7d108850ed63dc83b48f671edc1da47958f6a0ed23c9c7bb07691db63d983b4851b1e5414647418f260a32053c76d014d00363a0800c8e871d0c006459d864e16727b7c6571edd3e361f58f8c9e8f19547a34f538cae3d4a791c6531e453c663298f1892d3194c4b44f1b8cae3c6a105c65704151b9e32a86e685bf09cc16f42dd84e60b72377c6550ddd1ba632a86e88cd7194c33546658ca61992376c6550dd9024e13b8092850b09c414245458cae15122a0c6570a813bb632b8eec8a87195c2a145478cae151a0d6c27503593bae32c8eea881f196420744118cb2104220ac6590829186e30d8fba9dd3192c77450ab87e2120a400c5a7094220043f2c8030fc93a161148e84a15300c41ff90a78a560e2a852c6d31591400e2249002a147197c47b50a182923f1284fc405076a0e443da88150f51078e12381e2a13b0524366819b002a02341a9836300fe426e12382aa900b1fa44025099875a0e1a84bc149212b416c36650938da6169a848c403080a3a0c7d1c44509d63e8a3d3c041212101be3d388130e9601ba848c0430555423e2b485a6a11b14d42ae508b803e01ba844c1331ff11d8600e8760a10f03143e480530eab1e7c3aa476180e61d843cf87c90799421623f901aa1071f0482980728eb301cc3ac88150e9a01be062805280db01b4007806ea10318f4362507f89e60f7283ec69b08cd41ee01c8fb4a0f3031c26b8180a0ef00e482b4eff851a182477f8792838f073c00981c6a0eb01241268082a0e70f9422b504782ae0aaa801c4470c511e2680183c107863b1a3bbc7890eed1e5e14687a50f2d1dc640a87708f03411c3c0505d88a2056c82e507183de0162837ce9320db)) (q (ReplayFast.packedGroup 6 0x47d41e55223889603e2910c0392115487e086843b08c948761da8f1308c5455e2c9858d0cfe455a6b6c023020e022c03987570eb63bf43b383911ada107c04d521b82a6020290cd0d7086e3a0290bc153033548563118578a417414c90587c10795484e2b9857107fe48461fe8628a41700e43ab875b1dfa1d3c905520f83460032843c01f210d4836062809aa417014c20f8390a4130da413552078eda1efa902c4db079548062ed9200a4073c5c2b491d0a40300848b187ef23eb1d543e44761877647d43b05121803a44828ffc6b5090147f629481c6a3f71eac3e1513f8ade17bc1259075227e16328fcd03508d547de7db804923d947d601c80730eae1d6c77e874f04fa154483d51f388761e52871c08b21c547c61dd83bd077e370c73e8e3d1cf247be0a98810a3db20441258f9906c607e413050bf803e42fa8f5c509073d47a62748484a3cf0aec06851e58ade16fa8f1c385073a47861fe8410a15b42b43c951df875a1e2a8eec405093d43b61e190eca3b7426c8ecc15d0101475e227844d223d475628681d90359474e2b5876ca3a31eac3d951cf8ad61e528e6cfc506723f7a8e5c15f1f89472601391bca38f1a4c26e846aa38b0a941285193a3261b328dfd1bf0135470e3698916a3831214241863f0cfe18a28dfc00500a545d634591748d13022c8c243378d120cdc37451bd825a01da867c03f074e433a8ddc15b1f8946e60a18178a36f1f3c3d651b58a2606b28d9c3e308011e063c08178a34f035c2bc519588aa114c88fc51f0a4a18a2862c4030dc612ea821c039003e3c5c87290569d033c4c1da406f808a01ba706c771223d371682180669adb105c1c840259e560092685c3ad07092f060968f308fe3076c28881ac80df0e9c1ce87f1073d0096685806f1b8a04440124bbf816e1052012cbc10eba3f748ca806f1ada04e45df8024990f10ec8c284c51de64312012cc870056022c6858e0d004a01bc6e2838507e2030c04d87670eb62f025dfc08b1a163834012806f1b8a2efc74080c3234d3a0e8d28464977f2efc5e0cd0b00de3e746e24bbf80de371464380c30056022c6858e0d004a06bc5df8bc10eae1d6c7798767230a026c74183f1088a0e2c24383b92266142c8d8c63d0a5940c681883a2a35f11048d6c3c50ed946ae0808441028a127c3f087e30ee21eac06f80050721426e040909b010546a61f78628a34f10ec1fc84d708ca026c8d2c76b0fb945d619982da9c1b45d47064819807e20628d1c41b02f146860ae815f0555426e19c909a9df700a401f8efaa33f0fac7ea51998286020287bc4c521ed45d668580232332342c740806f1b8a0464039875d1e263f743ad876709ae0fe4061846502f210d421d814322ea35b28cccd0b00de37140888d0b0046467c3ae91991fba4656643803f00de371406191950101467e0398d0aa33b164423983b8a33708f404151998eb61d9c3ab8ef31ada321c854802900de371409c80c30116461404d8e8307e21114241848707160ee4274867f0a521b127b9d0531ee5465e0a18808a32b01bc6e2814302b605e42658e82a31b463483b50cda0ee00e41e084052199464e0ac9191877203e434582da9d0b11142404c879a1601bc6e28111190e01bc6e28d0b018e3a148c7c1ed00b246363a690531029102e20583ee9d0b342c6438e0d006201bc6e280c7003a044440a875b0e9e1d9c82b800501360fc4742838aa31710241f74e858a523a128afc01d22be41da8c4c1bd00353dee0a284411ef5461e1488160a30b05148c1c44101bd4486088912120ad46060238049055545fe018845508a642c41c54f1787863c5a823c159208d45f68ac83b8a2f7141447651759a1601bc6e28e81023205048ba5179802e072a8bbc6e30a0945d607a8089202f0fe480b5173818645aa8b8c0cf108945be045809aa2db03048b5c0cf10a545a62b78f028d07121c07c83350d05459e0608844a2cb14a487f516383da3c028b0c2bb01a9457e3a6915da0a63e7285fc74f20ad01be85f8f3100dd450e0168074a26f01cc3b4c7690eb943063b38772a06718ec1424e87880a456a73ac40503ef14d4529406f80de430489c8e0d0442342a037c06f225a3a0c68590331d022efc5e083a703ee39d40658e3f023e0fe48488e86a25b054c7e25091880a435c8a6915a9c7f41d484841f780de342c0fb8e3f177e2f0489b802b007e0194894c1f503fa42467cc8fc4a06743040fb8e3f00de342c81980630196424489b50c789ee1212848c02b177e2f0429490a907160a141fe81cb20bf45640d4912ca0672f045df90bf00de07dc015803f00ca40cc860914306fa0ff41ff9159228a41d41dc820308da417a819c03f03ea07f47cc807f032a065c19684f706d907de8198e811a1642fc0378bbf1782047c01f8fb71d0e008c01583a707f207dc73a80bd06ee0f0c8639129000a1d8c04d503380de00fc7db8e87217e2efc5e08d0b00560e9c0fb8e75017a42448a1915b07e20df4819515b878614d41c75033804642fc5df8bc10f521eb43b287cf206635b40458107013507de01f806503fe07dc7cc807f04b206528acc57322af15c431451558cbe42928a9c6450511454613c809ea29f00ac29481fb0716071c0e48647002e01940658284a29b1eac3eb514b88960ee28a4c4050721450e86090bf177e) (q (ReplayFast.packedGroup 6 0xe9c1c253bb81ae1b1a9dcc3e3081d4ede01f8fc500560eac1ec93b58312019a9d9c43723594ec62ed87eea75f17d41d583daa16b013c85a5149878245229d6c6ed1eaa0cc418b53ab8ce61a829d4c107021634ba394c729058619a29d3c22319c14e960fd81c8a74718d433253a186761bb29cfc315273b0ccc16f539b900a1f1c1e746db8d72121233cc6790db54e662f79256a72f0ae432281bf050d4e5631d82bd0cd54e4e2fa925aa72317e435b858ea71f1b042c7439781720e5c7ba538d8bae0f4a790c6391e4105563728155096d1c6e1a186970e354e2e07e9044a3bb10dc8ee5389804e4cf29c3c56d0b494e1609b91428d7f1afc314537f888a4dfa9c1c10100e51e4601a8790a703012c00d537f89ce12da9bed00924a94dee26d83cea6f3045477c5377809209429bad1f507a54d0e01c9342a6e7012c404839d0286100c24f537189de0f629a1d3430fdd4dbe15d8282a6db1f0c9b5c74f20814da6270935ca6cf030c0bc45a980961f1c2d488050766168a9b2c04500d14d8e1258fdea6c313841e4535f87f210b2070c43b01c14d768ae83d2a6b71f343e15359a2ba0f327c4c63b1f114d5e06388c91e46214a9aac01706ea0e7a8b1c02122c54d4e1e1932692b70f0c4ad9326a6a3138c475534f8da62ac29a6ca430e0a2a929a5c3a9008a0e7a9a4c3d511d54d1e2848540a68b439402b5343a3ea01527dac3cd23ea3ed283dc7ef23ea41ea9a0c7ef217f42fc3e14245863a0912780c0391e02439478b4fb986ba3ee299fc4d307f211943e98ef301c30b3c08780e0828f02340a380f4a67b04c403a533b83ea069c0e252f98ada4be299cc5270a4218a2400c0810106050c11e8800a66f49e493945a98f8e1efc40287bb094212740a18403010e0e8c11e852f0b514cd60c28808a667130495353318576034a997c3bf0b960f3a996c5e707a54cae1df83cc850307240e381a9050218a26e2c03f1b8a3f12879c039080a43cc1c8507d8236131421b907ca6530e941c15327807209f2992c4e707b14c8e0678954a643147c292900309014c7e271894ea31b007408c918ca63b031c429531b81020674023804906ad4c661f19317816e104298ac14910114c4e1d283849f3702bc7cd50f588ce43d43ee531188a21024987c09107dd4c3631f8400a6171384984c0c725c20f4a983c15310114c1604382cd047a0852981c6b70b254c061ac81f904d54bfe22284e923fd4bf601180731f021fba97dc15b01f54be636985a2a5ef178c1e952f589be0f42979c0cf0db94bc608e81111b954bbe017838a8f2300dc3c852ed87860e42975c5c5079d4ba627184c91bdd4b9e7c18072a5cb422c8fa83d0a5c704440898d10920b09ec48252e1a3ea016296fc04b07394b76150829101a94b6e43a886d083221ba912d22500a545e60079178a5b30efc2eb83cca5af21d42118870a5ab0eec969c4e107954b4600c81caa59f133c1e552cda2f20192965c0c310a94b26015838aa58f11e431f86c28c9712ac19e86ec856b04dc03a40a58c960ad4052828ca58b018c1d652c388221b72960d0b12039284617b82fb05da284253aca7513ca153c4f052bf877a131c1e552bd88220e8a95dc27b17094ac6139827125614a869508cfaa57304d418b52b783de07b45c340a9815a02a400d52b58b5e0e7a959c1350d721222958c13506c21ae418a52af8eea1f12956c0b300354aae0e5860f0509170e32b86550b85297e3238286929b253452f894f083a255a52fc421083e297a4a6ca51129a10a452b52a9898e4a9e1de83d0a54b0edc2f5858a8e8f1d1c40d52a38aa626c253fc799102d29d62ad855114d129961db8a638cae19542dd4963809a0e7a36ec9630dba298c20f841b14fd298e53d842515191b7621386dd084229d24efc9df14ca298c2ac8a6e94cb155c2ad8a6493bf278c4f2855513bd4a862028d00a53f179c3f7529d8be20f5a94dc3f91e294a662b483bf0ed93ec63718fb0a52f050c20184a2a40f481c1e752958876037a78ac11f24e63c5423252938f820f32948c437077a1e52947c33904a14a3626983caa5173f740bc5289826e01ea943c2c5040d4a161ae8266a50704a4366406f805601ba940c02b219d436e21d90daa4ff0fe486b527d8ef21f7293dc149010149e67c083cea4ef0f2c3e09275a0a649ce011811f00e549c601c8390a4df1bb437382910c1a199a936c5af24d7077c2a1526988a203da933c01b1f5a076415546818cfe1a041dc5265801e005c0e65263849e49860a88084a4bf04cc24143898c6e3cec1c4525d8e7a1cec31a8968a4b713d41ee4f478cf2207a390c04b01050d2e390833b0b623d1a18fc6f9063e0d2a530ca6113ca27842a589de94c3496c2ac855314c1496e534854d14c949662f087eea4af15bc2c7467d8cfa1baa7f9c4371fe5495622283b8a4a717bc2de5251877e173c1e6520386ee480a927c535248d493637185c0a49700e4924cf170b9e4912923c55f0e8a1eba922d1fb0fdd420e08c90832409490e19e86eea4831a3c240523f8ace1a3c2c7523d9f1e12cc19e86e88d071a0c07a509d8252427291dc445096948e61db858ca46f112c2415235876e120a919c04706a948c627490dca2bb45743e0522f89c2489482b522d9fc63e82915c01d023201ca914c74f20ed489e2709077244b) (ReplayFast.packedGroup 6 0x52e62b483c30f2952de1a0948181865202a5ac3310dd943760238160a17b1b8c85e90dca9670ee4a58c68b05b952be0d48514a95b050c0bf54ab89a60f4aa54c4c118b547a622291e8a94f13a424054a58952140aa51c6cb0e6d528620c855ca38b0a848e2549f84e209d40e5549d87760ef4727549b89b639829f4c5cf27d1526629a947aa92f0a7c0b05495880a51faa49c0ab055551e60589478a9231f1c402947aa91f172c1df9360a91b0ccc128547b8ada51eaa45c0190389416e0ad905b01f552267c6801a9ef303fc7bc54878876521a2d3c23f0b4d521e082846482fb0d1c268817ca90b09e4050548384fe0712a40c113030151fe0a28441093d51f622580f6a38347041dc528f90124a3c390547b847e1692a3cc33501da0582a3bc03f00523eb2a3ac249010a0cbc1335473820e0444a38c11f1a9546260e19188a277004489d546f84e209d40e6546ba86a51ac07c546d81f609dca35c09122b151a62a788f0a3b3011c8ec5467844238b2a32c35d0631518e1db858ea8c3012484d545f84920212a2ec04b1012053c84d545b8cae196402583a2a8b3052407b4dc7823e04746e34dcd9b9a048c6f552f5877e174c97a4e158442089470a54578492054403f5455887610dc6235453877e0ef47695451877e0eec64d544f84422e5a05ac24b2842498c2b785ef0b7e02d4133862106d21baaa26c6c10b25512e6fc84cd1be1512626084d91be5511e32b83a2a1ef046487b54458b160edc2405443877e173c1e45441877a50fe220876ca87b071c932825b010546b621b856d235950ee0609065000a0262a1cc0391e2d50760fc941ca86f10ec21b8d84a3b700fc8ed543584ee09cc07c5433899e139476a54318102055c84d542f82b60202a16c5350da6101454c50978252425a0fec1fd00c944c622a9130a54f133c953542b876e1642a14c7c12665509e32f8432a84b4994a11c641050949e693c8072a843054c042541f8a6a256aa0ec27f038d506e8ae9250a80f012c4049419074544167cc91049ddf159c10a40b5849615bca038fb70b7e09941338085016a0cf415f8eeea833196405b82aaa82f0c4c07283188cfb1adc33e541584ca099c15f8206a8271b0409a8f84a823041c06e5093878a424a560c5350b9a1b4c560540f86b209aaa06c5cd27d1502e5e787bea3570f048d549a5901226929d6cf69275943ce1e090f2a5f30f1497c4761803a1d82643c105190d05562788154a81317f483f54078496494a283c37b0a0d1ed61bd87b48f6f0dec3db533b8a264fc233cc02926750c961928678a56713dc9594f47864a3d1a7d7c14d1f5d50160af833b010d500e017838494bf0aec52f5401815e3dd27c6c6591f194ffe369890191fe22fc3858900a7fb0d7413553fb850a071a9fcc4ef1e114fde225812909094fd6360806ca7e710dc24f53f18d1615e29f7c7a91e2d3dae7b585baa74b00a49d253ed87523ff29f5c5091dd94f6e2ed83cca15f1d9c3bf4fe389b6119274bc0c101313a461d38f969d13112488f4dcf87764c9a036c44b025e121a033c12705aa052c07940418082019c85780688083010c0208ef5101601b2648c14d08a2049c07a47dd9b9e3a243ee83d119220eac795937107b2139c74893eb028221aa68ac4371e291f769ed8e9127d63a5c93f8f2b1a2a4f6c74887dd1fc649ca9f5cf2b023e34529edcdcf1d120f4464883ab1ffa373c74483d11922433e1d5802b1b893a7626584050782127a73fc4e707b939267e2928f1fbd373e1e88c91007e39246e7921b1d2e0ef401590cf098e39fc1e584050f7e3bf49ed936322b63a729edcf2b27b634529f4c53511e539267958d1522ba4fa472493eb1d3a0efc96953eb87a24d8c64853e99e5634549f3c4e122ba4cb29f2c4e126cd4f8e0a18fc4a71710ec9c58f30a7c34b3c9efd2af0d114f7628288c2a7b7086c72453d988de0ee29ebc3bd09820f2a967c3bd259d4f562018430a7a70cd48c84749886e119a350c749102e1a829b5d36b0eb54f468e28160a32704b422580770022464a344c0ff0d113e867d087550ed646fa8b7c0ff22dd4f3e42c842111b54f3631c866487a33cac1e853cb87fa11b480553c9877e172c1e643d187a234529e3c04b073d3a6e29a88c49c2f17d41ed43d187a208a474d4bcf86ee10dc1e0876c8eb316f42e0833d0aee12ac37543d1a78e1d6474b8bcf0f621d541e892211cfd2f3e1e88e7f179b00e48a447598eb23a4400e83d11cfe11145e68e1703da3c047858e9c979b11145e78bcd0a5242a480e83fd22f91d661e887591cfd0f461e893c79e5634529e2d32d278347d47ed43d187a23a449e080252787134c939811f07f248b29e0c3a507b60e9489c8e170bf6085c72453bf874a0f6a9b6c5fb07b5467623683b887a346741d2913926da2f3c5e683d107fe456470b80c500a24efc2fd8e49040a07bc493822d019e3ccc68a53bf87ae11e42c7519da6da0f445e78bcd07fe45649df81ed1c2e14a48ce53bf804a2f3c5e683ff22b20ee4224911f1fb647d422284731d2e162c975c3bd098e4baa9b6d1111c2e4f041e88bcf179a14942c3c51f21d50f461fe91111c2e0f447449313005e4efa1e8c3fd2222385c0f684471e160ee474e83bf0b9e4f042c38487090212f499a8dcf26da0f429e0d2ef277f088468a53bd8056)))) (q (q (ReplayFast.packedGroup 6 0x50c0378d1d2b5e331401583590ada068c04580ff00ca0aec50382cd0eee085212dc06f04b53dfe5588f2312f5096e12482471b4606940d985cf2b7600fc9b18d1d2b5e138401580c3269e07fc12d880b01023dfc0588977003613f40d6851f28994d3e68d957f00ca34842818f231e8f1bb43e8c65f269d06ce0378d16834b3f7cadd8da30492091c11e81a50b9e14d41e18f4719c215b42d287ff0f561f4474381b319be197c8ec8ce51016568a7a3c23d0fd60692503c31306221b0409d47eb8b9e14d41e1856d09c21e7e9cd85a48f3751fc3bcc7790fd506966938cdb1fbe14d40158b21163a0e3401f9363047a091c12495a90a8e0b840d181a51a4a47648ed880b2b46019469582c90576281a0d2c0c30ada14d41e184cb1d0e10143d487af0f5a1dc43c388050f9e1a2410a85a50b5610c42168f470aaa1b5c32e83f50f3606943cf4da38442368ca3383bf0b9e01bc9ac8da4a8cf01bc70c4da3844256ec01f946701060f0c1c69363047a092429a85cf2b0a36b46d1856d2b3216948ec880510161f1cabf92f51b61519e11095bb007e38a40418da7022214d4015838d007e4d8c11e8247049255642a394672b1647648ed8081101655fc032940f1c5a0b2432f84e3154a26cc28284a708f60ee42c192c8a8cf030c2b695590a6a0f0c2658e87080a1ebc3d691ab100a1f3c6aa85ab085a1b4c1f883f928ce57147124f819f0249426f9c5031be6197c26f8aa4ab93570c6f755c78842216a50dc4412b79281e32f8a1b0362281aae2c6b500d9570e2e795c1a98e3a1aadfd397063156f62028e9d21e2456aaddc03f0ad201bc86782232b760efc2e5822919d6334c29a84e128861f1c8cdc805233556ee1148ceca6c31f1c9b0556d80ca55b413055b9a54e1efc77e8e86ab3336acacc94c78f56531a8cdd19b0b49565630f86c4a7bf4f7c95440af815e1052aaec03f28ae3bd41239594a5a745749694103880a0514a3f844102061f843f187710f56557406f55b787aa2a223bbc77701b956d6789927eab672bfc57e82aaab6327d4549855b152954de0149536ab5f087c68455a38bf255fc13595a32b4a0d52ad6c5352b57197c2e68abcab53087c01255a78ee21f8425055a5843e2c42ad1c21f1625568626d84c119bd567e1df83bd1a6d56762f18d3eab374e5c1894d6f820e35baacccda51b563a1c6d75557823e555aacbcc1718320aaaa8ec5e32a3949760a4925ca57b189c30d92bcaa130184a845595807e01fc0c38268ab2710141c7559184422e52ac7cb7916f60aaaac6c5730dd1562e1108e26ab1320142d1558781560582a08c08b2821561608895838b9e4bf2527ca4f12aa109c537558181f603d409382daaaff17e4a9c557d882a39d2abdc6c10a0d55e625484108d7f1ab435f557781f603d4181826aaaeb08845c455438452550aa19c4db286555ce26e8ebc9ea318547a855718d8a55be30785789c2708a4709556d81560b04068556b89da3c2253aca7514de299c2a989e2aad304740838c3ea84f137ca134e13844a384aab3c4d5284d55961b48266aac707e40f982aaaac301141d4839c9b4708946d1555f87760f2aaaec0052291077693381dd055531961128c6498a7044408e8c52aab708943ee5559844a0092aabc11d1d190836106800caaab1a5c7f9555389ce3c22aa8c4052a9f13243698a8eaa9b1ad427b873aa4170eec905554b876e121a830c4e720c1384e1108e12aa9308846274d538442354aaa3c2211aad55161108e30aa87088470f4d5984423562aa0c6b9063154fe1108dac9b4708846d14c6584423192a9ec6c10b2154ee9b18eb317c2476aa9cc35f04d554de138827503894d961d49364aa6b0d5413454e984e253a2a99c6b9027154c685a9046aa5f04bc89d86cc9ebb04040bc8f5d00e554b67bb8814aa5745749e450558d9e415437f870511d5528e30586150caa528aa94c14901f549760938194a21f15e41dc4969a21e49744b4860d0ddd549e22b83b8aa4b171ca0f552383ca3ed2a90c68f0625547e1ae8260aa3b13341e443b5876a3c4c234551b808a0e82a8cc61f0d85545e31e86c2aa2b13d424255138ad2171c2c055118caa1702a87c3d50bfd54360a180dcaa17194c32a873caa133eb477a5507aa0e067a790cf210911541e055819a9e433c8439f55058526034a828c4f32539193e34990508c9b193432785a28a0f112c0978484834b06942834bd7a8b62f5a742c4e71d09540e08380728fe73bf43f98fa2a98300fc0fe8029225a516ca3b94c0aa03132ca4a51a3882e468a3a4c4c50e9153fe01f81fd1c7d51f6094947ca9fb0d840938198a8b304a42259458a87f0f04a1f54fb83de3c02a7cc347030153de0d4801aa9eb09fc15554f383be151aa78c44b01f553be13f82caa9bb0efca6e54ed826a1222a75c22d1c3d53a615b82aaa9cf0ef476e533d805a4cf2a72c04b073e538e39081df251d536ea6d8ff4a9c30314085809aa9bf054c04354dd8ad21692a6dc00f24f5536610b8e30a9af3f5425d54d5a552534e8fd9148a9a3196432a84b8a99f1f049eb54cd88821e543fe54cb998211048e754c982924a0aa63c7c3255153163228284a98743ec142864109115306390880902a23e6493381df297f3e341d141fd8052032c0fe54bd868637928c2c771230952ee2b483c30ed9) (q (ReplayFast.packedGroup 6 0x7fe0ff912d00760b4410a87eb2b8630323f5c1a503f607fc01d86190c2a182c151878da22214a48a7840122760d7436094c905be4ae2168c1ff225a00ec10a8f2b0452446a10ac1a503fe44b401d945b1df60eac50341ff8076078e14b82a9034a034440c403b807600f60d288190192530401f81fd28ae07ec0148efb26c654240f18247034e4d1c2a0951f255500ee0d281fb0052206477d803f26c637cc01d83c7074e562c795803d19b214d40ff8ce1222214a48fe81c9272a43ec15d83752afe476c672850319be1334ad441ff9be60694795803d0ada00ec01f85cf1df60e9c66c85352b1607ec01488192b86337c8ed8fdf05820aec11e94dd0ffa1fe43c382270342335a01ec1a51e563bec01f958b074e00ec1e38df303f600a440c9363007a07fc68e84e1222247f487d82bb23b60344150934e83ff069401f81fb005207fc11e87eb007500f60d2803f03f600a40ff81a510323bec6f9803b007e0e9c795803d2b161384a2187c10f0e1fe42e5856903f600a411e82151a36476c16082bb034206ca10ac23d034a206477d8df3007600fc1d38f2b007a562c27094430f8e20143e087870ee21fe42e5856903f600a43449093198a34840d9835f03420aeca1841a1838a071c0d08517042a160416695208367089c684403d834a00fc0fd8029255e00ec29a85cb077e53744029360807737cc01d879f1e56336a01dcdf3034a07ec01488191df600fc9b1803b074e562c3cf8f2b0366349c29a91110a5247f4a0081c921f60aec1ba957f23b6140ca338d24807737cc01f958b0f3e3cac0d9803f1be6562c3cf8f2b0b8e15a401d8f471a4900ee29a83c316422c740d28819017a06bc01f942f23b63f7c0408cc7055a08f40a1808b01fe16943fe87ff0eca1dc43d580dd1e2e0b441678001007a00ec3c687409e8f14d41e185c70ad23a1c3d788050b4a08f47ef4df3834a07ec40c8efb007e4d8c85683c71be60e9cac5956d0452375c88891fd272a43ec15d957f23b603446ed85031baa0a842668f469be742b41df81a5103202f40fd8029007e4d8cac582292ada553429a85cf1be650bc8ed8fdf057608f48fe8d4d0ada16943fe87ff100a1d943d587c722b6510c0458107082e008c04d4df3878e37bc888852923fa07249ca90fb06ea55fc6f955a98cbe2a92aa6c3c709165534ad495c8ab6b4564a9e556da83642b2945c11125163e72aa0d3012a8217fa856c1a503f6206477d803f26c642b41d3958b0f3e37441148ea3222214a40e3939521f60aecabf91db01a23a9c2818ea105421b4c268865f0dda2ac2856d56d034a07ec40c803f2b161e7c8568ddf23b60aec11491fd1bc142b6ab682290ada14d40d28efb007e562c3cf83c306ee07ec0149363044a0094ada942f23b63f7ca0e9301047a14a41be85c50bfe42b46c3843508763afc35c94a6ab6b3b14294957f0392507476485030cda0dd432f84e3154956a685491110a520ff40e391592a7a43eaab6c48b06ee00fcac5879f2ada553474387a921da11046a48229044a3784ad48024aadb06943cf8377103202f4743840509961ea43d691ab0f9e10b421883f10cbe44448768229086e361c7668ebf2ab24bae35c806ca55f08f40ffd56d00fd06960d281ff26c643a45a082211731446eae18b30a1a31d142b14da38292024a503c6570cb22f4c9cd8bec83ff43a4015803f034a186430b82a7055207fc5038da3166250bc0d690d09b47516cae18b1a940f0694a2d8a0704422e2a503c1ff077e14d42e78fdf0fde08f46d141ff940e06940ff8f2b164507fe0ff8a07834a185c30583ab204a4db429641ff834a08845c741a5807e562c0d2936303fe281c03790cb9e56347a503c1ff034a4d8c03782211c41202e037879f1d4907fe0ff879fa76e433a0ffc1a50f3e07fc896936321d234dc015911b007e42849b1838d225a1e246678441080a202c04041ff8f3e06949b190cb25d656d488d83bb1e5600ac01f936319c6333c69b84e101fe022c8ed8081052207fc0a1806505820aec1118d3b2b76503c50385c5059a0f2495780dcab77333c67180ff1a2604e416c827b059e2672adac03f26c650bc7958d36a1971e7c0d2936321964bae7958cf4a1974bac3cf81a521964d8c1e084c7080a3cacada879b19c556d68748cce8f371e6c34450cba5d6122c3cf81a526c6088c10f8f2b1a26338c69d84cf01861014ad48d31022a0fe4865927eaabb40d493f52eb8f3e069488dd3631e5634a23cfc79f2b69202e263803f28ae050c0a7849f2236202c3f2955d0f8a4baa3cfc03f0056020401f879e9c1b11047069122ab6b06949b182211c564b546d7528b8eba138494552d59f3a414c3e092d4ab5300fcabd85032afe07fca1855a39f3a414c3e092ceab3356d43ae41a5807e0694ac5c02b1f59286e0a28a1aaa9b570c1e183771bba3a1c2b6843723a151fe7918aa4a8cf132c2028a88a73714d420288dca6b317e4aa64da38f8e20149c341a5805600fc040803f034a1e7ea2b814f1016446c77a8187048e09822cbc38f0b2e4aa23bbc375035a45041d141a59e56069212dc50b0af2183429641a5a19e00fc6d181a519da334c041806f19d614d427085cf077e08f42b6879e834b00fc0418da3034a096c0378cd884b7092411e8da3034a56ec01f825b23b250bc8ed80811016) (ReplayFast.packedGroup 6 0x56c663808b0ede436a206cd23022a15a401d8d25098a54ea190d27f105e19220e8c1a5018204440e888090076033c0ad81d3827621120e8c0c10076033c27e88590996135c75e41a58076562406781d31012056c66380ff2b1200ec2ca857b0182171c06781d3088a0ee4404815b198e022c0a18b21163a012c00f8569081a0e8c29783750a1e56a477681d1034a05e43be87830efe1d943b888050e9e026c04c8f7901ba3f842d2805920ca18cc1fa8279056219ec19081ed000e00d467687970062072c30485170f6d069602583a30a1e111425e81a509651036204840d088a0ee401d80cf0096056c25484b1012610fc1cf94310a3217fc69584e312ed14661dc804b0d720d7c240873906fe4e5400d933b062510fe1ba83950a1e006c7768031124e07b467641d3963e012ca2d80c10b2a074c07e811301fe0094663844b077210fc1d195a9054a0a4c84d443f9a4a132c3dc88090d7202dc880848683a734945908b1d0096165421f83a30a5e14640e9903c8a33050c0a2880f198e091c22595a90771074e1e285c7003e03042b4877d0f061dfc3b288050e9e46fc2d285a300b24194a1d863307ea074c36c86d703e2001c01a87970c1214643db443f9a4a2c8458e85691012100c26583c5003e03040a180b7207a10443be877b0efe0f7c3b287bb0e9e1f348df849f09460164832943b086218cc21f86d903ce0ac400380350ab2154c3cb87b50c11562606081111f3a1d747ee9589232d56a62878542ab1312f44049589088a16542bd80c102223e743ae8fdd0eb61d9c3a7801f0286056c0bb833f00b246fc0f283f10902120c09c86b90bfe09aaac4c595018204447ce875d1fba1d6c3b3874f0ebe1fec025945b003e46fc1f895890746186c8cb8569097a171c11c92410996389aad3c55308615626404857b0b2a02dc208861f0c460fa48875585882202dc404556d8c22188c1f1852d0705553630f8578aa931914314553b878a10dc06784fd105e3a0493f47b99a4a165469585030f721b4c4bd5533aa661202a90c6850dd1465e8cb8178aa133b0c2628ec8864f133c06085cb077e15a4a6e85a3064e1264369879102f205fc3d081130691531e0a1903ca9870b8c0bb420b84164d1c1ba81c8a9831b4ca58d5890f5d50a61118c4ea68b4a44a14534180724d024a7c35504d524f6795803b129e24f466d9043185947f6888934523f9529e15d94c2a86300946638139059e52c4483493d929e24f4a18803b071a43e41148ca2a90b056c0435431929e24f401d915f071a43e49b1c2291bc14d861d69062a68b0fc4a42495188a2056c25a494f927a0e342ca803b268a14d42e790f9019e0eb427080c3129e254c4aa820b268e17fc397892712a215644ab5345a68a00ec9258c22a48342a4018838b0a2e148c2c0900324814d16ac29344a6a70e3487c534f8d1e11aa913c01d244d4d1649e838d0076492c87c92f984523172957c03b21f14aae35a9444927b00ec49e92ab1b4e31a48af8ceca5570f0c01d924b189e4b4c6124e89888e3a22945d4c71799491e84591f5279124f659f893ca4071114a53515d828a1a2422095a6a29f0084063878c927b457449e803b229e308c9e18c58a29f480c1c6803b019e088461784db01860eb42e7894f12aa17e4282493da2ba491c01d8c2324060e342ca80cf0186453c01d8c230186033c901838d185209ec1d6893ca48f4574ac2803b2a91480e01d9203044630ca901c3c3007608e48edd2d318b9457601d82211859453e1d6853512a64d1c2a085712a7924f649e82890a4a191c1c1511b900a4be2856c3c3080a2f343698f478f5a1f9424e4efb88a2056c07a4b3f80422cfa6f9c5fd07b9306621d81050c9d304601c8be18786480a59fc1ed1e012b361bb8437140f47445e648198a6a171c0f6851d248e4d4a405c12b00f51e3601c81ed0e934d1478b4649a7661f4a168c121042b1a6c23541e38a1615e20d2c6850af106868d687d30e9100f621b90f280774d8c0d28efb103207ec05e803b007a0a8c30586150c321924a2d8be1159a0eac5fa81a1225a304426382150f1a30620d0c1e3007b00ec0d28efb03f6206401f9363007a0684168880b074e562c7958dd91d6e347c8fe915d05764b3ca9d480b85a2068401e803b034a3bec9b183a71e56376468f87eb8bb64da2168c1a1007600fc9b1958b1015068601e803b034a07ec40c803f26c60e340d082d1078e562c79587eb19c634ec270911123fa50049ca90fb057655fc8ed8d3f0a0607fc69b47eb85a2069401f958b007a068401d8819017a07ec9b187eb23b6020415d814323fa4a2c6fa47eb877602f40fd92d51be237d420284c7222247f41f890fb085a55fc3e78df90f8a5472168c03d03420e3401d81a503f6206401f93632b161e7c6f18ecb222247f4a00939521f60aecabf91db1d9e140c76384d103ff197c2028a8c834307fc1dd803b26c600fc0d28f2b0452176c67184e107921f043c387710ff215ac59d8b3f2b16206405e81fb0052085469b942f23b63f7c0408ccf05820aec11e8143011603fc06e82cf0342344a10ac3bb0bb60f243e187cd0f7e3bf41bb87c1239e1fe42b59291087e10f4202838f085a10c429983fb0a96197c2c082270d4107fe01d93630f3e3cac1148d28807700eca2d81ff1e561fac58d822917b9))) (q (ReplayFast.packedGroup 6 0x3e7406091210eb600cc3a7801b00b200c40f68b888ebf1e041e3893d00721e0c5978b3d20ca092c3a5874f1dfa1f0c3af8dcf0fde177c29785c5249a2d0a3c1c3bb244d1e0601d8acf25aa2b8a324c3ad10a5146602983c705320a74245851902c220444048649028a2d7c49e8b508c932024324803b051e0a7406680c1108d192601d8af5127a2b8a28cc0530c9214643b7d3d70f821f5408a927e8ebf0f1c58b8b35127a373c59e867b8a5e1936125856f24a5192601d827304ee112c1fa80fb01fa04b40a184cf077a18cc56780c102f23f743e292ce8c67008c97346099f06205228cc05300762bac267848b078e0a3c14e80c1019a13f442c405380a60ba456e41b784ea09dc8694053836e2ebc5b180532b462c32029c0c1003e09d413b802f003600cc029874d0e9e1dc43e1868927ae2d348de8baa8a0f051422090f2881b0eec01c90bf240906de0db840c8963114482d440d97562d8c309828f0c4e0a7420080d107f24b2a174c03f2b1506de0db8b6305320a3c27483731776030c20681b716c60a3c14e80d1097a09cc13882e9173a12c418a8137161a178c9ae44b1897a11f43608bb50bbe4d747988b0c85d309cc1388345127624fc4a482e908fa242224bc12f07e910fe147829d01a910365b1828f053a09c406882e3818621320dbcb63087e06dc2708b0d16c60b8c07e833f203e3e72171c871023204045d583f5169906de5b1843f161a0b8c5ce849709622eac26d850711da06dc2068bbb0d6e1262206c6210c261bc436185890bc623a20dbcb6309622eac26d8271114609d447281b7170a0734014840c8a0f09c4451827311520c6c5868b63175604644388613051e146428387a48a3319cc3d08799103e036409d44b196c610fc58682e3092e2e74139827108b2138445488a3096219cc31885190f461e9228cc613051e141e378870b0cce23aa258c8ed0d8212661148bb4892f138445a42e384e609c417188a505ce2282171cb6309c209cc13888a905c6228a21fc43f173a0a64147836b16c609cc13884971756136c45488a305c622d224bc299051e10fc1b58b9d16c609d414e827304e209dc24b889f1152229495d8175005a213c00d803f0199125e14c828f087e0dac5ce8b630226125c09682cf1699125e13982710887219c43282e310d110fe5b1828f053a10fc09b83f51ff22d3456e80cd01fe459a21fcb631756136c206827504ee00bc01f801a881b2d8c147829d15ba0334060885887eb112ca1a40e19de60382193d1570d76164a159c04b05650c860f6805885674b7c9aa94888563002494c41f38f02016204fc04b28b607cc0fc809e842b148c2bc417b8236085204fd1a1010100de49e803b02f600dc04f952b1855027e01b817b077e24f4a9580c1003e027c27092470796001c019800500121f043df87c325321d943c3874f086a01642b4803b056203f407f8cc502b64c1407b42b18132026c0d883f119d603b60188d0a813f24f401b817b2a56007c0608b151632172c2b4803b04a6346c26792a70f821f1c3df87c30f921d943b888050e9e1f343c28689198a033c9238059000a002494c92911a3203b40898d0905661ae403683f1013e10cc1588553064d0ace68d85951a42140c36985071ed225ea076c5cb254e1efc9238009253203043e1874f00b21f243c287cd0f8e201426783bf0ad240f424c84972b4e168a01bc17b006e03b4a9580c30566138499787c90f0a465a159c03b01fe20240ad8c20834b4e5418940ed806e05ec2b4803b019e54ac2708c31018603b461784fd022a0c82076c03b006e05eca9580c31862138456780cf0b9615ec2ca948f0f821f243b887850d1230848cb80fd022620246148223184a00c407685ff0a0625da076d45b06be1ae418c831704fe03b4a98403782f654ac01b82b309c2069408a80ff1012056c66442b3aa56012c060857b0b2a11141dc84e1265e06943e180fd01fe20243a787cd02b605747ed81ed197e00c415983a306ea143c00d954d01250ace2228403095242ac216403782f654ac060804b0b960efc2b4803b04a6033c270932f0f8e1efc3e187c9100a1d3c3e687850c9a069408a803709fa34b4592882f248e3f6c0f89299064e0746297855327aa0e8a01bc17b0076033ca9584e110124cbc3e1874f0f8e20143df81d1006e41941dc8009086a4a6201bc04b0af6165401b83a3016e0a36208861f242900de270932f0f861d3c06080590f921e140a1817f05661efc8328009253200d401b8459034a03fc08983bf0b9615a43e388050c9a1f34129852f072a143ca6e85a3063a19dc2068b2d0f220a343d0844306920fd4a13440d8b9615a41df85a30c9a03042bd859504a60c9c24a826f27e225020e8c04b0b9615ec2ca92df073e4d547c6852f00365374018823d2ada4c5c40741a5a65e1f243c280c1232d05ee49e8595007606946168c93004604440258f9d04721d7c3ad875d18d21fec3b387cd1fba00c40e880cf018605ec64f83f909ae026c044801b06ea40c20bdc03b018600c42e38ae715d215a42bd85951012050c0ad8c430116026c1f89241071612f427484ab0a2e05ec65385ff13161be4a8941d1807624f4649803b1942030c26588091f3a1d747ee81112371069649e81a50452345a0d2c01f018206940e88d23022a10341fc88090286) (q (ReplayFast.packedGroup 6 0x1346b8816300e204e45424a878b5e3c6a542c0ff02c6030c8679170809b1e7c645804d1cf200e484b8dc923264484687404d950a0e94026839d001e0e7e989847b07b101361cf800f009a4784989439f9f1a112c1dc83a523c603ec345839f08220a8416d439f978a2f1c3458a8700620e7cab6868b0ade0b6c14f95a8a3c72a140968d0f074a02dc8f1803104423842046c44b077200ac0228a8723c60e74345808d016e03ea542cbc7178a112c1dc83a5150a1a2c543801127a61b32543c3a5070e4c4c321850b24212a1622580f701f2004400a80b123c52a0e1d283d8946308d4a754a2f950628bc518870f150d28be37a8703145d2a0e5418a2d0df22a129c0c23b046239c29b3cfc5007e4ed29a1c65f14dd20964128f358b8e14d42b483c30b4916c62d8833b0dd138c6008801500d12b2e11682351c61292e5bc8250948f24045258f351596291a525c6fb0e061bd45254acb8e261bfc5654a478df61bcc5234acb8e162b2a997c6f30dfa28fa982c29d0c4e1042973c4cb26cd4b3e00f90cca59749cc08f9598a57700e45e692b58f621d54845526d874a450696f804b073e0f6c4048083016e4504936529d8b6a077cad44f799d220e9c02291eb1ef14a660838632a523534c1e54f778046448c7bb95029d3b45248788e9ca507030c7afc1111ebe3e72863c6b5218d42ce12590b2a4a7142c29652478002491608a9227800a405a907c14124d13e861fc8fa0a373484c1dc506ba0ae41ac91551b3808a0e7c9f58068a31f0eac9b8404f801e013c8838386a2cf0eac99250d5a85e056c2588049291a0212869c14d250542ae1af873aa0f700cc7db505b82b612da818c5f5277d407e81092549fc313b494e4f83a56a0f6a7bcce9121aa4ef26e7c80907b212a496f4d158bda0f72661c10d1029305e1df928c85bb0b7434694b2975f04ac8a14511807e021a0edc1db0a221512526c63923652846332866d0c1e0a4c2a147178a524092221ca11088502b60568717147a1c0c55847178e021c5c52640ad8e261c4437d8a40815702ac0568080975734340858cc2972715c428a4b91854a54125c4c0b101c643825bcc08306720202252c4a50771200e294880296c704340394b6189ba53e25afc3eb0166024a5a8c6390ccd2d369228dce969701542bd8053165b1884309827304e20d7444f81350d860c4a590c809162d20b6228827304ee20b258ec6c129d92b760f68adc929304c403d494584f6274a451c27504ee4e021fac12907e91e8610180648f231e443d0489f84e609c44a447b9824a3fe23dac27304e21ee23afc1eb1115015644f87b5128a0ba414d828f00aa1d7c100405580aa228c4a04add83d62b72451c27504e214a40e5405580f2015413a82770036012c17480530c260a3c313829d159e2c5c584911122720e5c20080d3018a3e8c42b81e9880a2cba02ac28f05d20a6c0d7820104ea09dc00d804b0066014c1388079159e2c5c586802103d20ddc02a88870e9a09ec58888a315fa268e045920e928b0ba4029829b051e09c45788bb5128a2e5410081e9045a2cd47988887026209ec5e449458f6a0ba414d828f04ea09c44a2489f8f6a014c13a827104ee00ec00d804b13462bc45ed889f172a3cac59a81c503ca41ec2e285cf0bc6305c60d824b2ac9227e3da89a3035e3cac44f49a3934608844d18f2b04ea09dc00d804b162e00ec56786250536151459f864d1679268e029827504ee006c025803b0ebe02d456d8b8924962e5a4a4c35d062120b60a680fa8f6b20b40158031005e1ed2451c27304ee052409380f2905b228c007802f129200c458480530c420a6413982712b4a085c5868fb706ba2cf490d8311062615b459786ef01fa04d4093868f0d6e2c9c57e8b431fe61b4c3e9882d28812526018800f00a6486c4a48809028605241108b9316961104083952d22452526018800f12823edca27924b2ae9250610d8221170924fe2608d14914700c4017889fab222cd2029c29b051e0a740298253114624fc5bc82e915e225047d68031172a080444f4941914624fc1748af116f22504025878317b5251610481c492833cac4518b35127f0874029493b84362cd202fc4451e15016e02f805b0035228e79580531146085c4508b089147086c02948a180621d7a44fc0cd03d2031c424416d803e05a62f381ef268505960b4816d02ca268a0b4c94502d22422175c8a1114a0bac45e4865805e1d7a427c2392b2121360a193e4908f09cc13b94f0905f03fc9f247b98d6e0c4a3afc27504e214a40e645198f7e4a320fdc1fb2a6d014e02985190ebd1e5e0f68fda8ebf3cac1e38b030ebe012c5b4893d16fa08841148b6122ca2de23afc03b15ae0a3c14e80d504ea09dc00d803116c20314417451980a600ec13a82770a323cac3af804b003600c43cb87b5959e088456d479784ea09dc3af804b003600c43cb87b527862c223dac03b053a0a3c13a82770ebe012c00d80cd018e20ba3cbc03b053a0a3c13a82770ebe012c00d80cd00621e5c06387b50f7220be018829b051e081c3d247b996122e44222811109c23c2c31983bf172d1ed613a82770ebe012c00d80c700760a7414780cd00620a6c10387a516121fac5ca47a583da21223cbc27504ee1d7c025801b00622cbc5c98781822203048c7475f84ea09dc3c0875f162e) (ReplayFast.packedGroup 6 0x3bf496f8bcd1cf501069718d11005e463c64680411c8a119401283a51cf600e40f787491d1a2f246e5807701fa04946b9801f07f240b25e4c465004a4b8c5e4800d0e923a340208e45231e32340f783a51cf6344426b80590ea61d2c3a887451dfa3f743e794391d322f2c201907108660fc497785170aca15842e285e50a5e1f7427690bca0e3196c32f87dd09da17c4371873d09720cfca564bcba31e32342328025074a39ec0208e4503de4b8c02c874b1dfa50e474c87510f9e1d2474684d717920034218865f205e1f725e4c465004a0e9473d918f191a2f343d88755008241c4722474988ca00941d28e7b1a22463c64692bb001a1d241ff92ef0c7a3a123a4d18f191a119401283a51cf64aec006844507724b8c0208e4503de00e45e58bc924be0ff4804801f0e923a6292fd18f191a119401283a51cf64aec00684e71a22497c7428dcb0d02410c362902f1d31344695a8d10a5c7463c0628c8ca56b01045e2518f88ca434e3cf8024a06341840064feb818610ca020c0411fd639ec6e59031191a434c7958d10a1a71194012801d219a41dc006874d0e96414c77e922b28723a3474c85f51cfd1e36010878ca063119401293af1d3240941d58e7b268e3a6a7f5c0411b96119401283a5277e40c42fe87dd0cbe4d5c646802b23664092020c465004a010473d83a5260e4502020c465004a010464692bb001a13bca1091ef07ba08f474c85c50ada507a020c465004a2f2c5e4802b075640949d7918f00823a6400682a1053e441c9a5957d1cf53f061fc8f73234a53827b9c4d3208911965e58bc908ca3dcc6e58fc1191a00ac0228feb277a0fc41ff83fd09c2030c7958d1125c6008c7ce8f5f0eb6050c3b3916f013635cc044844b01f6006c805933b07713fae2328fc1191a434c68883a7280601141ce83e326bd3f067b98dcb08ca012c7e08e991f6e3fac95a8e449f833dcc6e584e11f82510a7f5c04b1f6e07bc7224fc19ee6372c3e090531e563e746884f739f8234447f58c8d1ee63a349b9cf3101fa3e827f5cfeb250211929afd3bd1d22468e32184009fd74c1c2324fc1a1a63dce2328f73260e00327b9c3bd098e0f2c3e090531e663444232848b2502323400e90972a0635ca232cf731a2200bc2328e8d1fd63f046e54feb89c239ec7b98d1107760f2c7f5935f234632329afc7c30e9e488473d51a38f921e1401f919927c9119673d83bb09a60f2c3e087d51ee634442328dcb29b64e2c6b944659cf60eec26983cb0f921e143e1874f0f7e1eec3e08f731a2211949108c8c88cb1f541bb803f1e6203f49af8d73087611943ca8567292a003404081430772468c25684a711b54d7e79880fd237649fc0064f739cf63dcc96a8dcaa1a74f0c7464f73a1a639ec7b9876119193dce8698f731cf60eec3e083cb098e44b400650d3a1a6323401d8bc4a1a703f473d87831b964d7caab8e7b0896051c95d800d21a6467c7d1535f820e35ca92fc44524bd4a46263800ca22b0f0401c8fa9898e4a4274ac4c9088242b273cc4bf26bd390e27783dc9c2341d493191049b93172ca6e4d0f89da0032645c437245613143ab87bb26e52f1e1bb94ba978b08a410d8e44950b00fc7d48e3e801b322c01d8e43276a2a1474a8f2b1a1e2f1c5e2800d0f82414c1168e1129fe3722006cc8b001a00943f792811cf12a166458a850076390a542ca85001a00942eb83bf20df14d4a4887ee950b3cac6878c8b1cf241bc88a8a84a0df3cac83752278002489a9e9c1ef256937267ce8dc89d2706a429d8b929d1717e435a9463218d322e645800d004a2f147458e431d263cac687913f1d2a0efc92885cf24961f1c73c880500961c8411e8249048e08842b685a51c2214bc888940707460a54880513f9f6e012c89f52339f6e41d49194e939d263cac1148d0e9d173a2c10d8d0ea76b00342f380249d17322c0f78e8b1b9200340128c8b256b179c9854e8b9e6203f4006802519163ccc7d08e8aa44b0eec9124fa1803e134c0628fa094b7188c296400d94b6343c0068f2f042e3842936c8f71e52225a867c5bb1ed6416252dc00d14b608d47494a5ba19e296c74a91fd8bda478e2b791e18a521632867ca85001941b61a387dc94b71e7c645801d001a53ec73c83a514b63a4c89c8a85845a384252dc235001b390c52d8e930bf62a146e4800d1d163cac9df8d0f1cf241b452d936d1d25296e7958d0f150a37240068e8b219e39e452d906d875646346454a5b801a2a148678e791d16372426b82231c22418c70b93471d2a171c29a8a6720da296a867c3a5277e0f64836c5fd09fd2a165428f2b1a1d2a16936803b191600347458e79023e03141fc8a851d2a3fbc2fa824b102241d41ee81850eb206242a2890b1ae3188c3078400950b047c01d8c8b0072007478b878d0f521ec470887650eaa015c0f2822923fa3a4a006c00d0f3e322a109d2b5287101361d28ffc801b41b474a856d150a372492d85c509ea0f6400f804d1ae2022c1d28f331cf2343c1bb8039287214d408387a912b61dc4006823d04265434042506d950a372427a93931a2a390c7498f3320d92a165428d0f02c6433c7988c8b019e47841ec847b2805478600f80c1009a35c41d28e7920ee410c3a68e950eca45bc1f892ef232613cc3ee8f190cbe217a8c9c3dd10b217c427187dc950b))))) (q (q (q (ReplayFast.packedGroup 6 0x34a4e955d2409482e9e18cf89fe71a4c7f951f98072421a8cfd2bb0019464e96a8e3c9adb35b494c51858d6a140a8bec00d077a425c9698db29f07012c7c187209cf339e41d28e3c9cf3031c5e684050f5a1f3c73c4a838cbe2af24d2c4e71ff631d454189a51c792a0e2738a82934b031c028816309ce033c8c990431c8d0d2e273844502a639fca10937f134a0d2c742516d9c7a3a1c72351678ade41d4125864d1eae02142df8ef10b15446e3328f190c6a162a286c50d003543765df8f8d081e0fa407d4ff58d0a1b9a7e0c405099210aa1ebc5ed07ad3d361df85cf26f53cfe85892c10c52191c0e64f3789ee1ad42444eef89b647e49024e738dca0ce425b4bbb90122eec0404e719ce238040f78c6a9ce307ac0f68c7a82070f040814e5f8996110472f4e6d9e6e437272fc1450782525474e87e1000a461272ac43b182138263068f3e9b8314340d64d6989522efa641c6230c3a115a5dec5fd1fc92b3602082cf1a99280e2b5898d87822b32289c1ad0c461874289952692e326344b2841912e128062a88a0293ff27fc5de8a010a9628125dec5590aa62ad24ffc55b0a9e15544ff43999f1a006c1cc8bbb81721052542c5fd0cd9267e8eb917c869f16141dc434d89de054c8ec808507ba0d341a78fd4909b16fc2dd81df0a8916ce82994ce896b4b74ac344658b322a4a099c01d219904c65dd8bbd109a04cc0988d0708ca39cca7f82211c11119609984650756397c1d38e55109a570c8968e6c88cb1194733884d096a3ff472f44b5826600ac4268bbb177a2a1425a8e6d0b663954ae18e728b6712d42328e67026600ac1c283ff07fa3e5c5dd8bbd008a47ac801900b223512d6099912d10991196099884d08ca4edc72f4465a33e04c6099884d08ca397c3dc8d6901164224733843b1e6204c43ee80fd267d119609993b7109904ce42684b5026611947fe8e66896b397c64184b51a0e267c72a84651cce04cc42693c725be012c6e084eb088a054c25b9405077216cca904dc1909a39b47c683bd098e532431981071ad11196641884d08ca397c9e18d07005e536c03b8d6901fa1e1a232c133190621342328e55096a341c08f93711cda284e5e6914d24fd12d625a8c8288cb04cc5098d0708ca1e2a509c84d260e4b2c7364779a1b61de49f94787811610ec00f8fc0896b007c426802f1e663cc47fa8e67026235a41fc87dd01165384070c0e10ec504ce641801f109a12d4683802f0266397c1d28ff51caa3ccc6b480391cce022c84583f90e9a1d94a704133990612d46838f31109a03f40998fa11ccd12d625a8e5f109a4f0c733899f1caa284c73683bd098e4afc31987c10f86041c3c3874f1ad20524407908b089651641dc823d000e0b347774a13a786399c4268bbb177a13ac22283b9045239c49098483026a556a4cfd3c31cce031400f80392416489440a902d097a04745098d68896b0e9472a80392576422c736874d0e96414c77e92732872399c739805f096921366e08f2b1a0e04444cf87dd1e9a213472f83ab074a320c0678e550182211495d9043028239b4739805f27013d366e080c31e9a00ac7cb83850c861e7c8b383fd07e2267c3ee8dc11e56341c088802317762ef472f8f9d09c2506c3ad875d1ce61d9c7ee937d0142520428182f510e211fc4765167933e37047958d070222399c0a084d710e21e7c2824f4da2da37024cfcdc11e56341c088899f1cce3d3472f8f9d0eae3bcc8b38e6d099e1a246b4812f0a0621c28b3cf4d1cbe21346e0916722db45b464151679e9a397c4268f2b1a0e37044cf8e6717762ef40158f97070a190c1fe941b26fa39ca426cf2b1a0e37047ce90530f82213464184e1074e0f2c1dd8e54909b3cac6838dc11f3a1d747ee811122be395442688089e9b267c7338f2b1a0e3704940932522ce0e947a68c82a50339b43cf899f1cce37047958d070222320c0608f9d0eae3bcc3448d6924bf04bc8b8522da4561d6c3b3874f018204441fc8c8c933f0fe46e08f2b1a0e04444cf8e5f1f3a136c916499f9b823cac68381110f3e320c060899ea3a3132c28351bf87ca443a8dec6c911d9467e9e18d06a21b04547d04f4da2be3952509c4b52af61f724d0c24f010d267e915899d8eb616c63a78767191912d61148e70869f187c22685b1096d0d3625a84b9089e16c217fca7f103d0bf613882b905550bee19d910c85170d3c145834c85df0bbc17382fd05f62682177c2ef133a0bfc50942ef85de0bb44cf4f498e4a1bb217ccf4d1e910bce17282f905e6284a8c7c0411c26088c674516b85260a9406a511b808a0e9c01590df00d23d049f5951aa1db031c0f950d1a1a21eba035c02b074e011403550bda25a4a025e2c225178941c637f932ea05b008ca814e9982c624f2749c377287d3a3626d94489cf7516ca2e4e4586ee43b26e5c5211d25227e098889e8f6b0d7c3da406f85d201ba6b9c5f92605344600791bc816702cc8cf4b6d80a62db25f7c05517dd20061e288008b530f142d44c8d803e46fa140d49f05012f2e2b691d128712f26a1c853522361eba3a9c6850771192e32593a101091d263a2875288cb1c849e38a8707b501068c7846500824b8c8b544659a2201043c5802f08ca00941c2864307e24b8c8c78c8d00ee03f4092813326e210046b9800d003e0f8c045809b0ec6) (ReplayFast.packedGroup 6 0xc04186806300c2207c89d89b701e635b41b694e8903f06348f393890326118417f830b061a04f4565881e90eb063415d887186c2034240fcd2f045e33ba40dd3a719a5083e4ec820f13a11e762258447012511865d584608f33086c17c4461a6620634185830d0912297c0148461092307d44db4461831a0c2c186830104e235b48f3818706a23bd41b0947d06db534423042ff84e20aec0c6830d06020c2c1b68d6d09220344a158193030e0d4477a836101ee0bfc230449186da35b40c6830d28560c2c18091610326061c1a8836101ee0bfca7484618ca619642478b5d182a12442304769854e5182317c18d06ba034222dcc2703da339a09ec13d08b518ae2b785908923124431580db10e21c2443b462b915e1c24454449190fa1c24441446190ea22b406d888088bb33fc10b8cee86db0aec068818718e90bfea1584b685e3047c93987690141063615d88e3031a4dbc0fa80d2831b3d9c15d9033031a0bc422e88ad057633e4471829f06d6064c22e842311510bc60c682bb19f2238c14f836b032638f41b686f1030e0bfc230862f05e219cc4e188170f320a1432282d30922108c4e285591395124667c82bb11c60a7c1b5818711010b4e19182d285ff0aec67c88e3053e0dac0c988ed0922063687d88d9057633e4471829f06d606340c990fb0912234471e82bb19f2238c14f836d0de20dac0c3845d21f6117c17f89c9144e0c8c06d82f10ce6207c3ce881b050a18ac4e142ff9c7a117c15d8cf911c60a7c1b686f106d6061c0c982a708ba43ec31682ff0ab22754178808d03d607bc7078c8900520a1430886451336257a4ead0fb0576531451249c385e24eaa17fc9c313aa0c8c06d82f10ce60bfc9d54e3d9f1233e447182bb053e0dac0c6819321f621b64388e3d10d92826046821d0081238e4718cf921f628241b88193031a21b440392d69c7b108c43a49a7934e26aa504c2bb04e22824151835701a137ee02082191a0536ce26284c11b6d26ee225848091c70aec4dd88e296e7131c7d5499b81fa529c93480750f1d238e07e8a09065e35b422e90fb05760a147b394a70c2204f447180f324d2004403b8eeb091e003408e8d2c91c703f4a53936f22861e3a09ec0fd16e604f2442c11d011921ee32f8d928923108c47e448f93361244442848f10f5124e3ee800d099a0092248c4910926238a504c2bb141253a26b7c32f02c12eae15d89ba937f26644dcc7070de626e24ddc19301a126de0d381c88f1f1e3c4db811f1add26de3c78baa936724f462a499b91de236c24d887c8e6b194c32a8734933326dc4dd86fb137d265e4cd89b3132e153c4cc49b38ab64a8a4cdc99b136a15444d94cf98576531467c49a7932a154c4d34d6d8caa0cc4a744cf98576034c15d82850c164dbc9d281a729d20d4c0684bc38aa623ca55cc55111e92ade0c980d49413182c1424a01828253c409c478f823a04243c749ff93fe282455c8a01156d2dce230845f11a12d9e5b38b071656046c5894b6796ce2f0c08b8b7296cf04640918b6698eb01240404b9f8092091c03f445d85760cac142860d05b5116e09e887108b621b209ec87711b211744764125803e0fe4a70408d811a36cc09e8c75173e003467c8f331e62390407e81251ab6007c04580c507f2026c3b18ef31dfa436c5e68143101238f267cccf91cf200945cf800d077a35b472084c71bf618ca73cc08d1b6635b4720804d1c7a04f463a8b9f233d35b667c8b9f259600325cfcb9f004a02346d99307243638f48f88015006602346d98e791c823ccca648cf91ada356a73cc13d18ea02346d993c319f23cc4a6d80fd0f0e356a723c11f0ec12e7e09e8c75011a36cc27783dd07b217141d28e3d28420d3411e902f0bee391c0208569283d04f60468db3225a04f401f8e7907560e9c5cf8e3c9cf300ac0344dfba2fa041c6ad4b9f827a00340128b9f005600fc0324b9f811a36cc5cf8b9d0196570c71f8e46827b02346d98b9f173a44a409e8cf9044237ea4d2c4411eed1ee61f1839c827b02346d990891c821ee46ad912d217a4edc0068e3d004a10141e084c127c61de2046cf2b19f202340129193027a00347958cf9011a0094270880900de050c0ad8c751ab6031c00e8f5c827b3cac67c808d2b460092046cf2b19f22694006808d1c7a04cc3cf8c74811b39e46ad89a5027a39040b18b9f173a0e9404691729cf326940068e790d11269609e89a51c8139e67958cf90202036409e8e4102c61dcc3b381390046030c0458e79013605141f890309cf31dcc3b38f2b19f2040406c813d1c82058c01180c3011604e404d83f120c20034645cef30ef64b9a1cfc3a5073d04f69058025027a003421b8e791e5633e408c90d318ea48ac3ab875d1dfa3c4c64580410c9e1f7400683db0be245048b64c8b827a39e47958cf921a631d491587571dfa003490580251dee391c1e29439191638f2869d20b21a539e6006920b004a39e41d58c74a08b3e0ca72413d82c611648228cf91e62489409e52818b9a197c5644f8f876e12ec7c785b7067613b43745225a85e056c258845100920214a46833305b645d62bb83b8a08b411421a843b0772356c0ad84b122ea0212822c119241600943cf8c752456135c3ae8f132089482e9058f3101fa48947d08c74a44b058c9058f3108b204f407e806f2376)) (q (ReplayFast.packedGroup 6 0xeac5678039053a189c7ea8613051e19ac312829b0a8a2c9c4168b2f086e452420290f30f5e050c4028085047a092c59e85351e6a1fdcad8482d83d23cac58f80cd07ba16841d58acf0c260a3c3358625074a0a6c2a2829d09de13b458180d51686031c32f8987130a15442ec89350fef2cd4450820688ef0eac14d828f00620e0410384768ccf197c063885e8b4307a479580cd07b62c7a24cc6d322b909d606683dc83d33cac0f48053162e012c7db887a83d307a4015802f159e003c02a80531f6e486c59e8499165d07a67d6803300a63cac01d8acf00aa0a6c1dd837705320a3c14e8275164e0fd4ad985a117c2473c59e87a923de07a493845a180aa15ec02986250c4210d42208b2f23de443a13ac05304ea10dc21d8b2f105a2bf213ac0550ad6176c1dd837700a62f849038b3d098247bc59741bd837a2e14174829b051e082413a44998b964a2a23bc0cd0c4a184c14d828f074a19ac12fc54513fd083e33589fe83f719ac53a41bd835e3cac4a08b0c819b07ec06681bd114225020fdc1bd019a12640de8071046a24ea0dec1fb037a097c066829b051e0874586820f1709097e066829b051e2e5459a820f84ea43a410441bd83f606f40668b0d1e5e2e120dec299019a0a6c0fd825f0bda09447ef81fb04be17b40de8b3d047e2c242fb8b43051e184c33382990c421ba4066829b04a209cc1388209159e071c0f78589041e273437989ce837b0a3c30985f70cce0a642f680cd0536094487482091e5e2e5c5cd81bd047e197c4e6425f8af6015443a8b1e83f703340fd857b00aa11dc12f8217174911de0668217043e2e7212fc4771292097a23bc0cd042e2c3212fc28f03f617dc14c80cd04e609c41b983130b1207ec2f6861b019a0a3c14d81af0406184c2fb8667053209447ef8add038507ee0668223042e2ed2066c5a10bf63cac06681fb04462cd20fdc5a10bf603340d7884e819b3cac2d0828f0c2617f433382990c4217d437485fb05360a74139827108ee306c5ca8b3503f609d4578825f044a010459683130622563c361847d019a21b223bc5a10bfa17ec31086130fee1b0c3fb8f2b132a09d412f85a1114e09cc138831108ee16842fd85f50c421894887486d8182415443147f79e5609cc13887f704ea097c189886c84eb09d4138803103891fde79589948b431884309829b05320a3c14e87f7115215ec2f785f900aa186c5f986e90cce2fdc5c68221043e2c7c01290e9113e2b9c1038b6d019a07b40608931126e24d42d086ff1246097449248a99e561fdc5f788a9132b08a458448a984462fba3fbc8a117de22a43fb85f316963cac436c229044e2c423fbc5ff10da2fbc3fb8f2b04522cf2436cbef03f63cac1148ace8fef2fbc454805306d20efc2b485c505360a64147829d04e609c44368f2b0a2e08a41138b1125620c4c1888b270d1e03f409385812b661fdc7dd843b0286304459048a997de3cac1148b1e914f188430985fb0bfa1b12449c4eb02a63f4243ec03716d921ee14e804b260e4af243cc37707862f2a43acf2f171921b6018946e8f4f094404243eb803a53ea1b6c3c306ee10ec5e54351874a4f1a185c7c326550c061d2878a8387226444a854b112506f60f781eb15b506361ea8978827b0e9482240db84e609dc21a843b25f62d4a031c525133d018663d811f184d01769988bab00c206341858301061a0aec8f3818706a20d847a793970386018c06d805d06d9036e24481c3272e0df4034406380c20aec8f38f4f03864e5c322818d04e2018c43a837d008601a2031c18d00c2018c5d591e706c20aec7a781bd03864e5c1a8818706160c04186813d06da036c436436d84e201a471880430f4e03cc6b6836c81b7017443e887911ae234445380db0036107443d83eb119d21f64ca88eb003622a443e841901b6236c1f5887a932b105c21188e100362d7c1f5c3eb24d23baa4afcbc311ed23c64d589950ab626a2471cdbb1b6636e246cc1071ac5234e69a821d1a010b4e01d82d306e5230e2c192528ce7047c1148672915f08a4457489d8de62272457c10702223532456d54b271d22ae37a89bc88bb1174441c21b04423802440ccc10442354243fce2b044234a22bfd4730afe332407f8cdc80c3018499844619a0e1a4c6814061831a018452f864708c20aec138849101a221d61a88ef510e3186420044918052124240fc21d1a5d018615d806101a115fe08a8f6080c30634185830d032604f403042ff8216330217cc21d05f101860c6835d05fe01842308733267a15fa399c21d19fd0bfe030846105fe06348f3819306ba0c2c186881f267a04f4399486b9cb6085c714481f827a34ba399d4d91cc51c2639986068aff08741118e0085e3008c178432f845254fa030cbab00c10b4e197832d0a2101860c6830b061a04f4031806108c20bfc0c6830b061a230c43588cb05a6061c384857f10ea23c2384c46105fe19ce0888de885a70c2c18082e105a615fc33992691da204441ec8de91d7e0d741b084cd0436399a339c0710c5d0b4e47888ab10fe1c24316867305a629fc4e1462fa752363a031c63b031a0aec438866680c34cc40318bab103e118417f818d0616018403a862f1cc621de1148cfe8c5f0aec31748758846234a40fc18d06160c3409e40638576034c0c691e706a2061c0c988750616) (q (ReplayFast.packedGroup 6 0x2bae888852907e245440e34adda0064062565c111020e1c5c08e807104362b2c2b780b51ab62b6e44085292a792b2e56584c7077a0f2c3e1874f211600cc1148fb71ac92b2e1148d9523de3592540c107023e086c6b048ad8d8222b253fd1d71e1529de15b82bf0395297e14f8291041112b6256931680ff53240a4801500fd295621b83c52439119e3ea8795247e119a22fc3a508bd289e01591b2944b484c88b4201857e0754100481b865e206a4fbc0d725dd276610d8f2b19c1275620483a293a3516c5b549cf889a0ee238bc7171a86086c65e82171e5e35024e6c3a52271272e5bc816083ff13240ff458787fa161a4e4c681258d27165e6914d21ad270e81b83c8935707bc9e049a987ca10024cac3bb080a131c24f40d18152034238bc717132924ee08e8632914f0d7c39b47178e2e24ea3d1c47b08ea421238bc7171a9201c45a48b470f46353c92887c120a6205445382291a9a08841128d411a8a267e2949111242654f23d1c7171a921e8c11482251a9a35144cdc56f0bde4e3a4cac03b187125361ff93ca92773cac65e493782c20cf4492c5c1115216fa491c4a70eb20ee4454c50f0a891c5e38b8d4d1e5608a465e47178e2e35044548d4f124630e42fd93bf167e351a491c3ab26d91c5e49187171871248e7958cbd1e1212f44548d4f0bf64efc29491111a8e164c1f894390d1e11e43d48d4b0faa51cc23548a98bf6385c1d291671e11229ea388cbc913f136497b47a3a786352a31dc1ed1b59167ea7b862884cb020c023826528ea558a22fcdcf22810c7e02f958d094905ce0b9845f0f460c7a19cc339292509b631882f504d90af631d82bd050d02e605c92ac8b333fd47b4858e8b2f450c2949111242611fc2c843b1880a0ecc1d884c70b2e1f9424e85990b3e4aa443ed1fb071d165e20283b10f5a1f142cb487b899242b243ac56913191ef62b683c30f7920b62e68bc88c4f29dc2108a8081b706f401d80da8c2710ec94d45bd829220422d0c56b0a5e0efc2e585a484ef09cc13b845125f511de00e8b630eb610fe3b3820f811604920fdc0710275036e0de80cd0c4a188414d82990b42036c12581fb23de1c842a285c12aca1baa0fdc1fb049607a404187210066083a0fdc24b019a189414d838d0a8a17040fd829d051e03543138fd50c2619ac042843f07ba11961d6894c887f050c06685bd076e159c2e08299053a09cc13b84bd0eb212ac392816104d203e40f280fd21da2dc44c68b7483f7014c0668aeb15ce2b5c1ee8083010a00cc0a184ab15da10dc74e40db8b4206f40f480cd0c260a3c313829d0c36036c0fd93bf07ba0f6c21f866b1faa11dc7d68033041e11945758ad715ea14d478b87a90faa20b454a8abd080a173457684ed15f120b632f8af909da2bb420290f7084e25aa333c8f52b8e2372232c613051e19ac30d80cd003a11944168c0288cb12f430d80cd0cce48ac5be85351e2e1eb43f2846516ea13b4ad58b8088cb0f0c21b8405131a119424e482d8a6a3c0447a855b11e5199e00e87570eb63bf43a7943920ae2df2107cbd515c62da400e906a83f7014c30d81e900e20334309829b051e2fcc49e887d17a22fbc45193c711420e04103820e81b716840de887b105a15ec02a81fb15ce2f445f98be72872036c72287a883f70a6c14788a1040e07ec43d861b019a184c313829d07ba11dc9fc84f90cd63f547d680330cce2f7c57a8c1d181e2e5c3fbc65f080a07b44fb4667853a189c7ea866717c617343fb46678c260a3c33580cd0a6a3c5cad887a910ea199c7224875880a2fea416c1fb10f6186c2d080cd0c260a3c1d683dd08ee12f427c84ef0cd63eb4019882d17aa2ffc6018c070a6a171c541482d85360a64147829d0cce20b45788bdb1816565c8568c1a905b0a743138fd50c260a3c33580cd105a2f7c60e8c0f10db197c2ec8405153520b62e38be10fed199e21a843b086e199c5ad47f78c420a643758613051e19ac0668be322aa2f62333c27304ee54a206dc0db086e2faa0fdc87b0c3603341ed81fb11422fbc3338bd117e614d42e38a668ccf033442741fb8c360334309829b051e081c0fd45a1837a033414d828f053a168473f866711464c1c018805316da03541038b8d15ce031c3d24667819a39fc1478627053a3f541d68fa300a62db406a931d15cd168698286670b422b8c57687f71f5a00cc8a487ab0f8620b457380550bb64aa2416c4050c260a3c33580cd053a496ca048ad701aa2be432f80c312dd1686312829b0cce15140668621053216844369409105a1bac5ef824b0b8121b60668bd1075a0154427c5db118d20b6309828f0cd6033414e925b281203545b48be3018e197c2e689868fef189414d85450c260a3c33580cd0062081c53a84770759199e14e804b1f6e4af22d0d3050c260a3c33581e9019a189414d838d007215142d08667075a2fac53a80550bb60eeca9146678c260a3c33580cd053a496ca0480d516ea199c60945a18c4a0a6c1c685450c260a3c33580cd080a16841d68a5314aa153c52b45a183d204cc2028613051e19ac066829d24b6502406a8b810cbe03144b741e9819a184c1478627053a07a47958b1f0b420eac1d2866b159e3f5458b87f724b6502473f8b0301aa2d0c59780c70cbe10144b747f783d23cac58f80cd07ba12f42d083a5162e) (ReplayFast.packedGroup 6 0x2d7600f8e96806f058c01b4b5b8ca6528a5acc37729712d5e1db946c96a30edca3543f587ea42721b7c2b9050d0c36186836e84db0abc1364201857e08025a7c647051127f6212842713f92d36227917496970a547be4b49a36e10b25a3ccc70216348a5a1c44b1e152cf63089594965b10ec0858f7296430fe406284d308592c5e093814d24d12c462fb8fe48207132c0814b0d8bee3fb257ed27d22452bae1de951c94f7178c098496f95d6044c53d45bb92de3d5c2dd4af98cae194c53a4af58bb62d32578c3bb085a4d6c1e542ff87863b920b9c17305fe33fa23fc47f0d8d2bae6e38a7b0242337256dcdb909a636da565c11519fd2b0e10e8cd495330ff424183ef277a35a254bc9d91b7929ee53d8111022a343253dcdc719ad0cb6228905a84030cb412c837281a7096410040a9816e55e202dc2c50152016c069431d863a0d2251ac445090928268c0808685870b0c5a8496f8b76077c2df490183b6006a3f6cfdf03aa39223ccc2f90f321fb4679473b844e282236dc2a504050b262b78a630333400c785415188921a04243406995522aac3858a3a809b0544083804d2ad205cc088871701fa01a43609413188e032c1ae831925723a2c9cc88071eaa31349ff8c4a8197086c61e409589ee1b6a034c2291891013602682c9020e00ec08e802502e6044438b80fd00d2362c95983610d7213dc04a90c70892032c0cc87390c724e54335831505220b7a0ccd41306c21ae488492b8819717ac0cc409586c213dc5aa8b53012a067c0658e3e833313dc790819e812b0d8435c84f70c061cfc39d8f21272a066418a833d1ec901a602682c9020e00ec6af811d004a05cc088871700d2504c04a4069809a0b24083803b1abe0474012817300d21b0404ac2351b0d01a637882c9020e01340888717023a009401d802b0696197c6af85e516aa2d4c034835b1c7e36143788d890c0a52d4852406982e61bc41648107009a03f40888717023a009401d8d8500560d2c32f8d5f0bca2d545a980691aee10144808195033e35a44b78a9b012a18144a68a7a9203032c0578e3f0c0a2a6a034c02b074e011403495bf1d210b2601d82c88757197c48088fd0df222ea164c21b059106de9de83fd07fe3a4402283a7005611241e881b723d618a21a5cf19279a0e2a164c2c9020e08a46b242c9820e0474164821b1ab50b2610d810702e61b0407e857b00aa01c45a78261090e484c56d4173820e047c0a88c45043600ec6b0404d823e013408381110e2e05446228b5916ae3fec2778d8d07564094015838501ae35c4321862907c6558488e8d78809b05cc2bd8111020e1c5c27a815101fa1e7cab4925b0696311c1648c3d272650240268fb9189631346208187015e132420288258a6a2a22164c4f50696496c12988250c021ae41b095150336067ca8384492486034c1648738904b13d41ec834b188e496c56a8ad30be2498c83a8c4d220a13241ad865f033e3c8c9a447d1904a3a1a37bc4c90fa105ce22f810702a205cc3cf8c4082e7047408381110e2e05445658111020e1c5c0a8811d02e61e7c62441e18cbe3f020b9c4f50696496c07e86c11a2a17dca8a94ed088e11249e6840f0dce061c0b98d9703fe367a0c3c5471ea6078404141738a6a061c6268d9902e63f120c3c65f15862b1437b8aa482e714d42028a99152a2a2454b86f70dae1974330842902e625ac0c38a34959713d461f804127da3f7c7e2912d07ba34542fb8d6b1ea64e845df800d1aea50b43ee4a818a6a52c4a1c4a41a856121246cd00323810f4632c865707350986744942a82a30444083871704c2054410d8d5f023a009406d83d101fa23646bb804b1cf6515c52082211aa929061ae827f14812366130810702a200e446c82131b1123660a8821b04c2041c6af81110e2e47bc95d8d8482a3086c1e88111020e1c5c08e80fd15020d2c0a892bb11b12ace32f84c90861054627a834b272650240a8800d0fba20b46ba415180a20d747dc819b2a0e034c0a882bb14812a06540804d1ab92a0627a834b272650240268d6b1afe36046bd8fb906ba197c26486d31e46066c55881510dd9290618894650d5a0b7a317d11f0b150f461308111020e1c5c08f8d8307a2358422f8d7925760fac6c68f1d1b210f4608f8261020e360c03881110e2e0f442e285fb0bea17f43178d910ad2364c22f834d1af23634440c03922920f0429a94c087a304440838717023e09846c193bf1c8635e495d8d8c84c304440838717023e01c4130878f07a2220452085cf1b2215bc9c885e31b2529060628023016a364499587c10f861d943a7908b00b200140f28aeb2a8d22061308a8087a3098408f8071045218ba185cab115661c2c52042618222041c38b811d01fa2b2c10d80db04c235d46b3830b0452366a185c0c50d82504c74594651b2e367c9ca92bb0cbe35fc73d82bb10bd098608e810702221c5c565821b01b60314011807101fa0efc1308d5b04523594a0988d9098e0f2c3e087c30eca1d3c8458059000a0794575888084c30984185822900810c2e06280231d160f4497a87c10f861d943a7908b00b200140f28aeb1aa50986062835d15e21b04a3292b90616098412482df0c2a187c306861d21d52bc611483c715e2492c6be4af186ba39ec6ac827f2a810c2e0f2939700b251343a785c50615)))) (q (q (ReplayFast.packedGroup 6 0x1e0e01d8c3486a705a47958353044600ec61944eba7621efc77e87c7100a176c1dd85350ad249248ad85a3092a0ac21a9c1691e56085c7a541699f7a391c7de801d02d21d8406d80fd071a492c11083530f06041c2758b9923de017c7004b999ff613ac1c68fbd044200740b4876101b6492c07e83530f0647bc08344eb871a3ef4110801d02d21d8406d924b01fa0d4c3c18107222a380c05a82291c6d0d4e1c68e331c0e2e643c19115020e38e42758153242e2e7c1a9836322093ef69e190bf04424114869904f088a08a46378fbd1e16431a869d0bf04420eec95f84052b861efc8638efd04520e3c297864d18df00ec6374fbd87760e3429a92510f7e3bf41c784031f463ef2863c03b18e142fe11083bb071a3fec10d8c63217e380c8968fbca17f0884ae192bf1c0e1efc78587bb086a4f8c4ca50bda43624f2456c6c10bf20d7c9c888ad0caa484a0b7c6b509ee518c39a816ea15b3e8c7ba92fea033131c2029018a14b3e74083509f89ee55ea84ec43b1eed42161308486a0db11148f7942111260ee4124958ca0d711148f791d91f46224c1dc8fd50d0a4852830c4490771416e27d88e8a0ab0ec4617504f807631b2822c03b18d540ce13083b8a063112c04a5023a7863992351c6a30e6d406627b86b511b64ee4207844709010ec61d883bb09a60f2c3df83772765405e32384009ff73cac3cc4ff1886e2f344ca93e318493f26595910b1e153ef696981069f57452469a4fa9824655527cac3ad1a993e2604880fa9efb570c7304f619ec24cb27b3c22318c53d962228fbd203d04de09b8ff883b313840ec4f61a01a52da7aec21900193d56113808c9e9304847d04f218bb6173c7374f1d89b6041a322c64525dd35866b0928c9e2b35841e64743828626520d1c1090116068c16787430ee64052788c3bb1f513c1e2f388969dd7502c9eb4ee5889e0ee274bc5f324993a2e27094b69d13030c1fc8dc49cf310340834e438072390a733c3e317fd36062708d810795390e85f83d29c83017c6194d7f89ca133c69c4d6da5fe34fa688c56f222d0d166888fb683b30d046bf83d281a335b409883450119009e01391cb007e3f7c12890130526076406880649c7b3f147ef91cd27a138c63a687650139385e27284cf1dc1383e27284cf1c752e062f08b809b8f02245b44dc58f821f243ea87650f0a11ac04e82f5030136ce3e4878527c9367ea43808b0fae1d9c5b44d9988a2035c6b8910e9b2f092c6a44d8b819e030c48946498d0219226c0c039217d26a629289a89aff1f243c294809adb0d04836464994c63c1c1dc4107820e192462a803b1e56041c66c821b1b69353e1be8a249367444429483fd242616443548bfe820f041c01d86491e56308c08389b31a9e313c11c8c5d15b2014c60d4d4fa2ca4be24d9c649020e0f1c4d94c898bbe136493c49ad8d02115a083cd7f1a9e041c1148dbc820f35fc6a78d6d191208846d08b6500a63c2c02f9111088e112c6dd840f08da1e8c38b84c7080a041c4d64c899afe32246a74d7f8436353a6bad11f222d35b66a786491ace00fc1dd821b1b7e14d42e787ef0f8e15b48cd4d67843631426a7cf2b15863cac6708d4f1e5619246118d6d0a5244442b7802b1e160f946b390ef2a7a10026b3d1111e160f94294856f1ace17ac95291170d5e10026b3ccd719aa2c1c02983c719ca0dc49e6834309be197c6b38a3c9adb3cac66a821719a5359e4a685049a9f3cac671853519aa179c1dd947b100a353a6b2ce8d1bd91a0e09680910d05358e6b8838a9ac31f043ea8b2c9ab73fc47db4d599e16111c224911f23bd354e2f091cf25251e868e491cd007e009c7e290751e5e017c0b0829501561e826a7c7c725b135368548387070a148c56e4d4b8fae1d9c04e4d498cae54426a3d5a119b935163aa91629a8745dc25d4d41a3422822686c24b04c9341e22383fd261d33e62229230997b14a42c94c89a78636e261cd3c319a9307601c90870fdd306e87f9399049619347858a7f0d023d5c88f82a505260a7c2298bd4981f47d49eb4c0b8286056c86d8716980f0eb44454c03aac6520a324c051078e033c0628648936700ec4d98c5e97ff07240e381a90c8e18a25fdd2bb18590dbe323836e83af075c7ab4bf7897a15ec02a85f90d6a147c2928735200605be240816ba426163a0b3c5e31f9105960b2816f02d6059c4874be78c86413a5e5c7c117952a3e99b83af1e29028654686ff151d0276050800301392f8e3b8868897bf0cdc02f8f5497b741643a986ea97b30ddc21b909e97ab058450445a1877607949548405098e1efc3e18efd0f9a45241c780330aa6019405e84308737012c390823d0b420e8a027c3a5073a013c1cd4bcb8bb63e525e4c1ef03da380a5e1c2f504d92ed61b0873e8e8f5514697469f8d3e398c2e88ed68d3f17742e38e648c630a54811426d8c6209b43a3869e80eb04ac03a4bab852e508a5d2c2cf1abd0a8e14b82a306d52e761608338973738545cbc21f19e92e56112808c970b392c29a8e5c9703172c68246558ca6195439b4b7d852a0a941044b759faa02dc25b4b71876e48f2432cb711b891fb601d87ec812b04d404a47bd86ee1ef22cbc8650b2d2ade1608ab696e34d9c1ec478782161e1a5b6c3c12a010cc61988f48895b0fa42564a6594ca3c425b4c115202d) (q (ReplayFast.packedGroup 6 0x53fa2d0c56f0a5244441f885a10d1e16422d0c4d308c610d4785454196562c9ca7f8c2e814b029479585411a764ec42d08f2b0f861d3c91087828b433cac2a08d05078e02943018d3b27621f0c3a787bf1dfa176c1c6810702ce00c4410912d007e34dc2d08405112e237c9dc80b303764b22410cf2b02ce00c41dd83c7071a30d41d681ef24e2278c02c8389084229ba3f9cf2b077630cc01c92bb211634d43f9874a8fd3049c16b80f68a8302941c6810710420f1c3018167071a492c3f48029007e4fa4a7985410a8e24042888623054a368a410c03b1e56492492580331866486c2758c308fd33cac613821d186519d61fe91108b4f11148dc43f780224b421c9c5731dc90ca62b894ae814b0ca40524353839a2df417e432980a207f60b383c726a506662b685a682d34ee454540a5871a041c0b38f2b078e02940b48329225a00ec01f81991a6e07f49f485350c0a13dc47390a9222219ac9dc88f5083a2372194cf2b077630d461885351f464944201887c82d302941c6810702ce3cac1e38169007600fc0cc8b9903fa0ca429a83530c0a34fc33690a286a7122c1c690188653041c1e388f30c0a13dc26388e682d33cacae18c34814b0e340838f2b077602940b4912d007634dc5cc906f1a0105a679583bb186a30c429a85cf24a249243e38033100a537c11e9386814b3cac0b4803b17320294ae08d30814b3cac01d8b9909160f1c26080a50c0a416a052d3d70f861f343df87bb1dfa10dc26081671e5600ec5cc83bb0de20d4c29a8539167610144ca849d06523bac33a911107260fc4410842b014a10b21a9c3bb2b250666014820a82d33cac82a8c3482cf059c795816906a6309401c819919e64ec43e1874f20ca0fda3a1c5db25150fde795816902ce0e340838353184a492c67a83f70fd233c21fbcf2b02ce05a40cc8cf30bb60d4c9458c2486a73cac0b48167033233cc01d82f883333cac0b4816716162c241fb8cef14a233d42b783530b8a178c67b91170a4a147c0cc4353871a1d0c0838f2b02ce05a45288cf5150633c42678e4306a529461a9838d0e86410c083435382d23cac0b38c2506a62a0c6788a510bce00ec6734a8382d23cac0b383f700be33ba528c35302d23cac0b3838d0e86041c1fb8cef099e0f4c3df87bb1e16112c5b68cbe86a705a479581670e860eec1e38cf50a6a173c92887c7100a24f41a947439e5605a40b3874319ea15bc1fb8cef071a29442e285e70bc6339c67b864d2166075c88b4a5182d23cac0b38a51184a00e43a18cf507ee33bc02f94d519e12946795816902ce0fdc677874319ea3c2c02f8cf1086a00ec7e28ce70286179c4ca474382d23cac0b38743249630923a1c5cf1e5605a40b3912d2b8233c21fbcf2b02d2059c1c6874314a233c41fb8e790fd347bc0b68ce687ef0eec1c681691e56059c61283f7020e48143e084db0e8629446788b0b16120ddc5419169197d0fde795816702d229448968cf087e70fdc1f987e894cf0fa42074a5182ce05a479593d70f7e1eec77e8ff08e87059c0b48f2b077633d429a85cf2496494461287c7100a00ec1a9d47b19cd059e1a983bb22c61d2c77e927108064c9c297874f0f86480401c81691e56059c946867b0e8619347d58d2f19f234f23a1c35300a20e341e383ad03da44f233dc5e31f8d059e1a9916307761d2c77e927108061d3c3e1920100aa2cfc0b48f2b071a34ec5a08bcd251a34dc69884451f460ee4083921302ce35b2330c3f91fd51976330865d1dfd0d4e33d803b06a50ec69628f29279e23aa1a9c38d0e86041c1d8867b14a20eec26983cb0f820d4c2bd805502d23cac1bb8217161e299c54191691981299e1c681071e5605a41dd84d307961f043b28d01248e3c423a1c3b10cf629441dd84d307961efc3dd835302d23cac10b8f0b225a3f1421a87431a010ec679581691732299c1c68107076219ec52883bb09a60f2c3df8efd0f8e20143e083530af601540b48f2b06ee085c5878d05150614d48ad8cc1080611440ad84bb07721b3c2b385a295071f548f994870ace0fc41dc91d725910ec61d881691e561d7a533c67b076205a4795912d0ebf085c68043b194a205a479583b1042e341233dca510776134c1e587bf1dfa0d4c0b48f2b0ebe299c61a867b186245a46b08c208cf70eec202867b071d299e0b48f2b078e0ec49248c31006642f23afcf2b02d20e341e383ad184e08143af4a5195060e341e383ad02d23cac1a98c2f15a215ec02a8a671e16390422484471862103c263840514a211b488f838294cf2a0c1c683c7075a05a47958353185e2b442bd8055186a14d42e795c1186211141dc8571242615041c1858314cd2a0e1a9803b02d23cac1dd838d150617142e785e70bc633fc68281310ade344478592550b7610d468092a10d9e131c24e8f712abd2a0e0b48f2b071a38fc08384e107a61efc3dd8a830ade0ee410b8cff24aa112c6808b6d19812a0e2bd805502d23cac1e3838d042e33fc5878d050a6a57040158d01088a0ee42b892130a824bfc098860506962a0a71fce470ade15ec02a81691e5600fc8968fc516f241d40a1802b077210d44ca8d2d166211242238e3f1dea447c03292c9057e1e8c4a6819e932b131c4ca8f7107a5391e10b81691e5634148968e03ab823402700c34b21452e662e785e71a09) (ReplayFast.packedGroup 6 0x47dc76b49558ec20292275c4eb0fdf08a405244eb89d602941c68111009a428408344eb89d6560c05244eb807613aa2d0d3c3014913ae02a84eb105e39bc1c6816700aa2edca7f85a1020d13ae0b391110a5213ac34c83f1014a0eec2b788212a7a1fbc098808d09be24ea3f7c0a50bce1fbc3e187cd12aa04743ee804d0cbe45a47e0800c92ab029411880a50fba178c97e44eb814a20bc811856f02ce02941c691e10b8a1fbc3e0905309d64292417c21b01491cce08c81171d1d1a6629484911c91186652580828b434b5405244eba9fe1854275455d9e160f948778400876313ec7cf83b08a83013431944eba9fe3c2c89686192142115a136c40107ca3c2a0ecc023210505b62ae87b70cb902960ec816d014a058c79583bb078e36044aa41d98a820764795816d170215ec05283c7071a180c4ca93c90f8e1f24402878504da3cd4275823d1a0214440a1815b105e33022a0cf2b02da3414136c21d03b3059c0b680a502c63cac1e3838d03b224f401d90f91a7507660b68f2b1732029479583bb03b209b47e987c7100a5264681426d83b23cac2a08e030a82059c13680a502c6014c79595b90cea14a48548b312b6a3d722a0c167222209b4052816300a63cac1dd84450772138490983d30b422c3a0ecc26d02ce42a40b680a502c6014c7958b411a76341429486752b6a07646894211889600c4097952f0d9a03dc291801901220b5c79f416d82ce05b4108826d014a3cac01d85410d321ccc2ed9341044e30a2399c5db04da059c0528f2b071a4d04854816300a630c456893e107de308234cc03102c6014c1e3838d16723e522a0c16d0076059c108826d014a058c0298f2b078e0e342a083471672089c58945419e560844052816300a609b43b6854102da00ec0b383c7071a0d1c9a08ad0868f00c47ca416d9e56084434c834704da02940b1805302ce0eec0b68d031a024a9c3e08f55161e34048548377071a0fbca65416d84223cac34c834702da1fbc3e48785043a08440528f2b008234d426794b687df112c09783b90aea402456e809107de2efc07a416d9e56084434c8347043a08447958d3504223cac59c826d02ce42a4052816300a64f840b68ccd1866112c09783b92012024454c80f4868f08447958733068e3d5468143479e5608441368167215202940b18053151604e41a3844519f213a432c901f09052a2e5a6844502b63f2c7df80850d8a407c9be824f090e024416d8a008e67059c10883c704da02940b180531e561db43038733161e04c480f901d1e32428a399c0a502c6014c136876d02ce42a439983468edb111467c84e90d72196480d43478fde1f243c28211043a02947958d3d199a13941a380ff20711cce222815b025e3efc366809126f908460b391651e560294136805f0422179c6808f0b27c2112c660421187760f3479580a504da017c1bb82111e161124223844b27be0eec1e687c30f9a09b4052816300a6059c7958aff2672208466880c3080a2aca206d3b9222108463e087710f7e3c2c21a844b0eda332c07f8211202909b605281631e560eec1e3826d09c2103469885cf127a0f4c67f85a18f8e2014a4c440d814a3cac13684e1071a058c0b383c7081a30bc1d6803927a633fc89c824b1a5e3c4457a8d2d0a5e3a5c9ee440d9e5609b401d840d0e6634ba206c56f014a058c795826d02ce00a4029852922220ee46b8859107ca43bc7e4426d84da1034052426d814a058c79583c70b4225541364995875a231a136c26d014a0eec90287c10eca3cac6828acb244e49224aac93d0f051686052838d02c60eec90287c30f9a059c79583c7132a00ec2d083ad019e176c06183f912aa509c2f98c36932b26540528163077648143e487850f861f343e087d509b63cac1e38a8b09fa045406183f90cc24f9493f942703023bbc32d81431a720cfc3478fa501092a2e13680a5077648143e487850f821f5426d8f2b1a062b2c06183f927ca3dcc8e38af1028610d4862813084db02941dd8167035e087490287c90f0a1f0c3e687c10eca1f5426d80c3022a0fe4a5b9427030202747b98eef087209b24cac56f014a0eec90287c10faa059c1dc9111086a0fc408a8fe28d33176c2f38d028a83176c2f18d3c8a371a6428d8580814b26549d891f90a8200ec795838d020e02942a08a8b014a150483d8f10951747bc61849958a8202940b391650a82094c06d8167014a0e340838f2b167247bc1258fb7102241d49318d35008e050c0a48f992ac633341b18269088217144ca48218bd634423f9d0a900620e2ca5792108a831fcc410838d078e15040b380510062029479591f924b206f45878f949507197c54d482182ce3cac4109477159d208605287f30a820e3408381671e560eec1e38377104244b4a7f90a115062c3c57f84411aa520860188ad11f291fce2a08167071a041c1e3882100a243e43f9482180aa1504052838d020e059c79583c710421684888805f27722a0c20284c71e1611b446d4a83966253fa537c6970081294621088c88a8315040b3838d078e01441d691390072294484393b094a33cac0b68d028b430eb489c8c328a833cac052838d020e059c2a085a1043a06f443e45a1814a0e3408381671e5601542d0887d961e53fc61345a19e56059c1c68107014a0154410929f206a1682410cc331672))) (q (ReplayFast.packedGroup 6 0x7a488f88211a722cee7ed91f50cf51d7e4cd89a2895f26a405a84af0ebe319c61288130436318a3afc75f08ba1d7c25780b51026386a3afc0b5095e4f0c675875f1026339c4d593d68ebf12bc9e1856f19e23c0c3c38cbe895f12bc409845d27861d7c257881308b91d7e59d875f16164f5a5a9c40309391d7e2578b3b10261d7c10b91690f0e330259dc4af1352204c10b8c2696171f0c3a78796895f088425745ef845a31da257c9a9016a30ac25785ee95e71e1c66245ef816a2992257c0b51a322bcc68d856f0bde092c2df83b9095e0212579d07b181e3c32326c03f007641d432689ca935343a44d480b515e62c2c10d8cea961700ec4d48dfc95e743a458549cb939602024d4caf313512c2e0378b0a96270ef42608778961702d401d8a649613197c6954af3836e3c2a000c001000a1d945b44acb8fe20e8a55cd57f0c6e1cda4d4c56f277a3a444d483b894f703444344a658442085c67d4a4b949637f410c8e0a9497087c10b808c9347268c67582251c15268e11095ae927f179c53d482f898210dc81b93328f4324fc727464d807e2de414a80ab0406430a29ece5f1abd149e21b812113850fb630f8092859343c48a441a3905e0e2a0bed3b9081e111c24340b5a27e02d20b3c5ef04964794785856f0c9a20842c58bdb08e60cf41c5800f010d02d60d18f2f02ce15bc92a80b482cf059c05280b502fa2d0c663417d814a059c05a83ed19b6349458f8cfd0346051434480ff1de61dec164817c87db059c0528d2502ce02945fd8167014a2c7c59194ff034702d45a18167014a15bc0d18cfd1bfe357c92a85271e6614f472c89a31b6d068e0b380a5071a0fb43d081a3171a2e3c6ac49a397c61d320d1c3ed02ce1e84944838d014a0fb40b387a103462d545a98d5883470e3405283ed02ce1e8401289a300720084785843506ee068a4d1cae915ce35623d0c0a506ee33b46168cc70072008482689a30e990fb60b383ed0a4f42243d043ed814a0e342b78b23163e3c2c92a84470892349488f840f25922084202894d279a449c695417d82fa34aa0b3c21b02cd0b2641085eb0a42149c164416782ce029406d8ba907da36dc11094ff1bfd27667e28d5f086a44921f6c0a5016a15bc92a8e59080a132c8d58f0b0896357a0b3c167035e02941c6820504ca301a0b3c0a502ce4d4c6344167816a02941c6856f21f24aec92a8e26824b022c06281252052016205ac167014a0fb45258c9f13b2395c05a915f1bb9059e2bd8166949702941f689d90076395a29ec0a522c631e21f6c3ed13b2036c1c6853c8c9b17bc12591e50ade298c785864d14fe255434f81d71eae4164152829321662f521f6c9d9014a3c2c21a857b02ce2994012812324e61d6c3ae874f1e260fb463c91631bfe14a488883f108d21a3c34b92a502610fb64ec80a51e1610d42bd81670ade0e3494d8a4b026217ac1f6858c94cb276406d838d0a7a2764052857b02ce49cc3ad874f14ca488463c4a6593b2029478584350af6059c2b7838d2536292c09885eb0d6e0fb42c54a4b89ba130c6db912d1cb10fb6174803f00563c2c28f8a4b14ca0fb2525c56f1e160ba453185bb0d0e475c8ca845693b315ec10d81668ec32df452f876080870a9414980430126499a1f6c3ed00352656363911092bf07a40f58c24905f4c342c5466189ae030c08a865f16c220bc3304955a32a0ee2462c0cf018a2122417c7cd0efd1fbe86090da8dc7257c2ad8ab88c93009406894bd1b6d09961328c7903d631a225bc6e309da12da132c1ef03da37fa0f4c1ef08b5059e052838d02ce09940f48f2b0076092c29e8d270bea41d4a0a453d8c9a02d432b8c1a84cb02948b28f2b0496349c59a8b390bea09920b3c53d02ce3cac3cc86491e56036c0528cfd161e3c1453f867da5763402324c0a5071a3cac2b7855d0bda3c1453192570b761a7c10b8b0914fe086433e8ce882cf14f4052838d02cd07f66b892ee82cf3fec324816703fa3cac61346499e5615bc2ae85ed1e0a07f492b85bb0a4a147c34f8c25159e1924115867d1851157610b8cec83fb07f47e2453d8aba00e41c6853d1e5e47f46978d03003e41343a587511dfa3f743f78fef069a3eaa3f7c03900a22764060811516c234f42f880cf1f5641e426b84ed04ae25da29ec051014a3cac0188cfd1646349c58f8529222215bc87783b9043216441f280250d020a043148b7d14be06a428a853d0ec30bf40e6469f853e3d5c7b5455d814a1574797879f23fa30ca2aec4eb1e56349a275c031222215bc2ae41fd8bda3c142b78d150b763bc492b416798f243a467e40a5814a08a40b387ef014a0e340fe915f020e292c27588c5023a0134020844b012a1fbc92585a18bc63b8a275c0550b421fbc4ca869e82cf20bc02a85a10fde13ac0528167078e0e3452585c523c6457c0838761009a2b2c4aa824b00fd2b2e0188e63176e3e52525cc1d0fdd255602a85a1132a1fba462c9550fdf1fbc5258acb15e6231257ac225008123161c683c702ce13ac87c84eb196e059c01883c7071a082c29a83ad11892bce275838d078e059c87c8af315e3094c06d8346959713ac1dd8acb0f820f2c0fe84d319552b2e27580a503fa49d46554a998a525132525c7ef14952a2e10d8b94949713ac05281fd043631fa0fec4eb03f9265660081672496) (q (ReplayFast.packedGroup 6 0x301e2f08c07118f0e9c4634aad9a9a2ab2603c5e1014a041c9b48d1a97cf035c1d84bd5a38a28225e8c0a51c9d2eae62d80cf018a2172556c4fd16e6297251fc5e109fa2dcc4744a0b8d7242a40188361012a4acc27b8449088e400c39f90b103524e5479d81ca8d9700c434086cb1e7a429a394c7291e5e3b1472c82351a491ca672c8e27045e3b1235ec25301b642a439440698da601a22a0c0b50de215047b486bc8e6707b450546bd89921af2394c5290cea455a35ec7290e21150679580b50a821b4c35e8069899201a235ec5cd0a81178e99094448a830b0c05a85930a5221fa205ce9108164ef2161c6bd0de2178c1618a3f0a811af61618baa8cff36bc719811919e9178e05a82c30de2178c33f88be85870b0c37880b50e29174e292858a85870b0c36985d28bc71bc405a93cd1e32446c336866506964b241c182950526184400783ad082256a41d140698de22ab4a5a8f6900d1174e2e986f1016a178c7b488fa8bc702d42e986f10bc623ec33fd4b50d79178e93788fa80d349bc03442c38bc63cac16186f1016a1ccc33f8a3f8d7622d633290a28cff02d41618f2b0de21ccc33f870a8e67164c294870b8e66385468942c3916a178c37880b50b3213343858503058522d605a8a3f0e17178c37884cd20b50b0e36094630de2120438582c311691b9e7fa86e70d0e0ee25d5c4cd11d12d4e02586d3077a13343df8b530b521eec11e852f101e4a5c1d14b9b8a0655ea1d7c3af21e92e562b688009717085c6754b538096174c26683c50da61f1c3df85a9100a1eec297909307460ecc5a94b81814a31da55dd2850492091c980910494933c645108a0b036a2aea51fc6f10d824e3c09a835d28ca3fd44038a468e2b24fc51f46fd9e32291a33fd11123c219fc36342f388f24442056c0ad05e61bf438a870515911bf617980ad14921bf452240f7824e03da557c297284a3002394c7290e012a061db8449088e4ce42c54a7d890206442434a3f8b9a179472e4a2796da0ee2389d3cd22211c3e38787128e03289c38088f70dfa23ea513c8ef11d61bec47449bf8ba252623f9c03b1c911a0e22386828ed30f0c540473b82a6302a399c2e117351aae70b944a8d531ccc6e646799e3228fa1d8c65917cd0a6e14d83b08cb751dca7f4641889a462a0b3c44d02cd0ca629083288c5700c479f45eb8af61cea17cc57b05f113ae05a9144863f13a418f440b86fa289a1d8c2a50ed10d3632d89be84db4c1c1a64167811e102a091c11f0cf1043e53e8123021d02d60b380b50bd6478a087c10f198902d605a816700be13aa0edc297054e082205ac62b02ce444405a84731e1502d60b380b50d5644e488893b9076102d65ea857b016a1aac557862b02ce15bc0e3880303b609b435486c117561fca136c1670c5644445ea81c70c8209b2557c05517a129f66848d6b021a39da1fbd01707ed28f60838dd0932b054ca6b47a1a9ee46a2315cbd50c5519e668c810b198907d67258cfb0f42393202ec029054a0a4c0fa867900ba430a47ec22519f522f60f78cfa917309fc18948679afe337c2648ce48d572f540b386ab0ade516c6e5858d0b22033489744e5955e13944ca95731bbd1c4e12b81308193032402e86791de91c2e55488b915551c1e5548a7d084e25da35ec70b0d7a1c3c38988fc8d7b22ec38388bc8d5728f40b388671b9615bc5ea858d0b22033435e86ab139e516c3144a3f900e3ca40e34a3d947e28f2557cb952a12379251fc16710ce372c2b78f0b28b6114c22a88a122624ce45c04a3d82ce219c2b78bd50b221aac51e8f0a932b13442618ddc89cb139474684cd1bcd23fe5be841091f3052407a48e391c6133ca4d48bf91ee23ec37988f8916b2ab455586f914751c4645a88e90e0623ba380c7110e0223fa452d29100492276221802490cf059c294889c85ef0044a4542ed90ce0bdc17688a490cf219c172886891731bcc556489d82ce2274315868113291bfe45f86ff0e261c0c47f46ff91ee1bfc47d470b91f223dc38588b8947b115c1f29110913b17ac8f181668e1b2d7c00d406980d21c345578713147d1c36387870d0e0e28f244dc89b113a226219ec33d17b5232e5c581309193232c46486f3119926860ac89a086170c2c8388aaf0df228f2600c659288d1a8e35191190e6d22fe45c88bb0df622fa5fdc5e7118d2f8e1f183a297ab14a40b342f3815a3ce455486ff14750bae17982ea972b50cc6b24b8f8212357a5c5c2190fb920be1fc882e97031af42c84b6d8d1a0b6a5b4c1ef27892bae62886891879299672793e11ab926a69e083d28ebf12b440444af89b652a20b3cf2b0ebe059c2578dff043633b24a0c23100491d7e0b384af016a204c70c44af82ce02d425782211a2d150637884fa8a77250413044af9026059c110821719f9059e05a81670a7633ac5c584af0af601547858b4300be11242238e1d223e0ef441085411c4517be0f78f0682cf26a405a81670a7630ac2f780b50a761d7c2574541899a15020f4c1431eed059e0f480b5095e15ec02a805f02ce299229dc4af1e16111c224857b00aa516c2b7911f04c244bc239853b0716004c28a41e9935212bc1108b6928b615ec02a88131e16112422381e9223e208457584c727892bae09893c115d52da611084af0af601544d4945b1e16204c02f8449088e) (ReplayFast.packedGroup 6 0x5a2115c57b00aa1b6c69c8b3109ee1ad416a85e3001a484c88b8529045633c236dc4590af6015436d85d7014a348458d8c1d0d6a131c3b7c5e31a9e297236dc4590af601545a08d3f17de347c26384050d6a179c0b4c1690bc5048e1c7816f079202d4091842b9a0a3404ae18cfa82470e3c0b7842b02de0f2405a838f2b3e10342eb80a51a32131c1fc843713864284091442b814a346a206c0a51a3d0e3e0b783c9016a102c69280b51a520f1467e86db1a2d05be1e4857b081a01541c7821b02de04c21c7c40d079202d410d853d0f122f441c78e4d1ca610dc60b90350f350e3eae18e65098e10141fc84370f36047c3e987d713863bf43e6838f0a9e10aa2f0c85d11be108420d88f71e762352206c3c9081a178409881bd02dd17861e4840d0bc23b245f58bed09ee1ad416a85e3004a484c88b85290456389a2f0c3c9016a102c1e4840d05d217845e98ea709ee1ad416a85e3004a484c88b8529045638622f0c5e1078a1b6e74387af100a26fa2f0c0b51d9e2fd45f984f70d6a0b542f180252426445c294822b1c5510361e480b50436397472c8e570a7a047c1fc90911c9502be0578415081a019414a86da8a7b0e9c9de8e91008a14943dc84008a5b14d42028a9283d311040f4410f8982043c93c43c99e5605f629683cf02fa396c1de8d0307924b4c6de43c982fa0f3c098852d0792396c2638d03077a0b5449d808c879305f41e78e5b0a5a398c26084372536340a1ccce5b014a39421cac12b011905f629683cf02fa0f242f0853d0ef6012c037876f098e033c41885db254e0e643e087c70f861dc43a2874f0f9a2bac063805903a2260c1ca896d10764bbc4b08517294120ee1f8837d086615644bf483182fa2f042f0477b8ede02943bd8c77018e0eb42ed93228ef702948e48a648edf131c1de810700de31441e587c10bb62f0438b8441019e031441891ce8a7b36dc29e8c791782357c34480ff1de61dec81f453d9b6e01bc7fc91c91c9603f429e45e187920f3c296890511c613f441d85e100de1dbc63d80c70bb6234a41dc4fd11c60ef46dc8437251a176c3e0883b239d24160be83c9079e14b46db8e57098a13f48748db7120a31e2474d00f26f10f261e783c902f917860528e4d0982176c474440f974a40521e4c9491ea905f61e7817d079208a466a840f184e031c2ed9066881f02946058cfa879305f429683bd081e0f3c09885e10452131c16a85db19fe0f2421b87c115fa309c2ed92e495fb0ef400491ce90df2bf493f45e1879e04c420785e102f9213e0528cfa8bc30b542f0479b823e3dca2f0c1f5074e213a1b3c2391bf907d60528e4d07f207d20bec40f079e04c42968cfd1aca36dc0be8c7906ce04447ce80c10eae3bcc344925f1abd0d9e6b2852d079e04c4207817d18f236dc67e8e57086e046491587570eba3f742f0836682fb36dc67e8d7f0d72302c72584cb07821014088879b1abe04bc0be886e9aff33f49658e569adb43048914d65879e103c098852d1aca0b5472b4d65886e33f425f929a881f0f3c7aa43a18cae0e821b3c40f1c95065e27b8129029253240cb819b06ce3d12293c3f90a4d07060e083169213030c4844a078782281a6b0c49f08060e6a6acd089020e4e147b080409aa702941f7d4eb1a390f3e79583cf043a0fbc0528d47843634721e7cf2b079d1a0e8a5857508964e14854900b15ba1a0a4d5c9ab07a53446025928f29c652fc85a430f861e03ca5fdc4c1099e37a21e7c3cf074e2fec1f743cf87de179c1f7852d077a34441e787c30e9e087410d9011186534461f784c70a5932fe74795c31ced21c63058870983b348427b8d1897df34fc27b8d309417133c6a34941977e2eea1f7cf2b07dd103ea63880887df08741f78d27045a38a21f7c21d1a4e2fbc5f8852d1282378450590a9183a3a8c26584052356361c20785d11d960fbc5e2440f9bc2044406188df015e103c20a90dd1226187c150812f05b530766938de11816328c0f790410ea220247ee8143022240f2505c21d0a5a307475f4941843a349c7668cbf1d7e282c4a04cbf843a14b460ed2cb1a4d282e958836109ee542c5054bb59d06083a3f7c7ef041d0b561b082d50d7204d49ca831894b7052c97742d589ee1ae45da414b8c22296a07bc14b05aa03da4bbc0c512ed306e29a8a04981f3e34603c3b9253a0e8a5d5d24f1d0d2d665ac8a3f8f523a1a44ec3111139278e3be877f0eca1d3c6464905818e033c42c48c7841e469493f4729822624122f0c3c106ee474a296c7290a5a39a42f088c7147e3ccc7348e61147e176c26989e3267a2ab6113800c93c731f41028bc913c627ec1d693351e6128fe2ed8c7d20d236ea469c0cf12ed231e1148d008bc339a42ed80a5118e393a296c5e10e5214b44698cb1147e536c7998d950f0e3b4251fc8d3043634d2469cf2b046a234a2f0cf2b0e520294037821b1a3514b6394852d1bde303c052806f1d6114b63948c0721d214b42f08baa8a5b43a4270852d0bc20f4c3e48785147e4e14a5b800c8a5b081429684e1005e178411989fb001a0ad427e452d979207ac6364399a8b6012c01780530f16500c96f93c723d6190c1cc852d155a0dd2607d3d31961301e3948c070bce34d49b48dee980f1ca4603823519be4f4c6184c07980e1ca2605c02b008a0e9c86f8f9b0739)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f043df90530f7620540db8d348a33320c1dc44c18a4a1302176c2ed08b225bc7d042db85b61a2c513437b852a0a4c3bb42eda62a012ca2b82d91cf60d8c98383bf08b21e3c09f882705da00348d6851886f3031c15e428b87f20314a1341b39e560f1c2ae85cb0ad210ac01b8107051606cc01c837906f5146e40c8cf086f70ddc2e58569268a2ab2145c3c70aba00dc08385cb0ad210ac145868d00720de6a10823d0a6a0bfa145c3c70aba00dc083835d05c2172c2b4842b077e165458a8b19075a134c60b865b0f82346c3fc84370a36473c2bd837b06f220dc41a88330bfe1cac378883905161a447ac465b82a6020400a8c9115e515762ae865a8d1b15b41bb84590b9e05a49a28fa68cb73cac21583c71a3a196c08383ad2272031c15e8cea8cb710ac60b87c30e9e0f1c1d6913919d607b401087bf09a6173c32d8153204e020232dc4591a3646b441b88350bf213ea303c56d1319170e0a98081002a476422884b12b02203430f89948b671e1c666455d89a605a2260d15912a910ae7c092728777173c99b410f821e0eec2154491a456414c5e5442ba7864434207cf2b19c50eee409810f07334434083410f821e4f0c1cc8f2b262a1e1c6674399a786029486541c182922e7c1ae812724ba066c943957f09f506de1de84c127e5043e06d91ef021e07041cc8f2b036e2cc48fb41b78bb64ccc3df8811029241d440991ed036e2c6c57f85671d250e6606d810f038247bc4098f2b06ae176c99987bf0ad6088c5e78cea838320440a4814323de204c1e380b51e56347466681c11a69043e40881491f6e011c01991ef24c6204c12583bb081e043c2f990b31a92558a087c0a5003a176c0878eb5073235ea087c0a5003a01c422c83bd1f6a043c0f2951e881f02941e380b52a850eee0528811029247bc40983c7016a3ac46be85b319850b0e1e387dd058600321ccc10d07310ebe2ed838e8733136434983af19110d86a4391a522dd05ee08a8d4b02f50bde404814321b61dd43e29332857b49448fa832083eb3f0c934809105ee44ec16b9548838310ec26090f2836f47dc12585c282d350e48fd9442815f4c549ce872080d71a341dc4043815e00ac035812302d21ae495984f727ee0ff40db80b5008506de0b4806b024602bc3018361038105a6896806f036e0af4057894903ea02d421580af129206dc15e81f5016a567c0358123019a17140528d191e2a33140b48b8a83eb06dc15e80af129201ac2e281f519fe527478a90a1198107d60578949036e01ac3018399015e25240db81f51a3a0d9e1118cea83eb3f140a180af129206dc15e83671aa607d41118cee86cf34d41abc22319e107d615e83bb00d6171426093330f7e1eec8ee41b7857a02bc03581230b8a07d4301821b06ae504c84f81b7004601343c480a51c9e131c93c435780d6086c0fa8603057a171429e80a5071e3932021c03f01062de43f982a7008507d6037912d00d602bc091835706c2086c15e894903e90d861b086b909ee00fc32d870d01050d5e05a8f7906ae0af405283671ca107061b081c086af0af405280b514610af61ab80af12920af40378d1686af0af4037821b1c9506de0db8094838304d435c84f727ee070215ec0af12920d5c67e840f057a1572207c0af12920d5c67e80b5043a349a1abc0af00d6048c896821b1cb20d5c3018e5d1d0e1ea43b8840f1cae427c4ec8094881f10dc7224357816a08a472d42bd80d61a6430141c183821ce415e831882d340c409383610d6e44442948871092250ac18c80f7028e53d2057c169211201bc035812309ee0d5c30186b527ee103c303808d11fa00ac037803f0ef644b40579089044a341468092a10a6a131c544477ba68e151c480838b054a4382303c40f02d201ac09184f706ae180c35a93f700de44b43c49089043202946848d6b114a4a62207c16900d6048c27b83570c061ad49fb806f225a00943bd8e5d171e392c72c8d5f1d0e11043d48771081d0d5e03581690246422401f802b019a014405a80831f8a16b40a783b90f3a006c1ab865b0c0e023443e823b176d181e0b49089016a181a1ccc65b043a2ce21abcfc5029e41d493184f7035a370430b92c91dea0d5c3d1819e82d344b4037806b0b8a0e643c4879b105e43a4418808d02d2089468048319cca3df4726482f80de00fc896806b0c0602bc3c48e57170a392c72e8e59086e12fc2028e870f5a1f9424f81430a223d4c46e479ba1d201bc89683990ef60864006879b278632fa057c02b015d1ee6090882e8f37344cae18d088ef70864012439980de02d43bd808d044e0e623bdc0b51e56181a386c6531f491b6e0f58baa8c0f08745e28dfa8247181c05a860480d701ac01581230de20d2c05a8715214501ae091870d0db6396c3bd83a70de201ac49f93428ef71c3436d839880d70e9c03546db8056048c37886db0bd2380236dc1230bca00ac09186f10ef6197c36d88f68ef71c3471481230de207ac32f926c8e1b00ac09186f1069617648514389880a2a0a035cf23071201aa36dcf23100e3ca478c92cc8a4f1d74789811f1e490e260158388824744b4091438f87f2134c547414d829a53f2115c39d26aa1c320b7c127033505a62698526824743a41e480b508160f242bd838f00aa05bc05a8123045604c46808b0f254213dc35a8b99098e) (ReplayFast.packedGroup 6 0x4eb435b8316889b12f435a85f917ee445c39a9213255509be1e3826f046e124a1ddc591180245621d7c4c709c237ba1ccc3cd05ef1f0482982f6872b09842404325890a1224130832386fa0f4217bc04d10290a2e5fd8ed084df383c6d884cd1b5506de5058d2c8237131c69a410f898e3b42051c4c71f4d018608780a300c2046c1e380b518fe176c26981b70fb230f20dbc1b71701093619982da836f536c62881b7022a136c781815b078e02d463f880f019e176c2d683f901860f4c6e28395122506de0db8c7d078e02d463f84af049a30f20dbcc7d078e02d463f84af29b631441de879b0faa41f40db411b8146043c0308c27078e02d41d78c7e80c3043c051811b00c1093605282f718ed046e640811b187a173c26987d8836f02345d78f668237536c2698c51005e01d4046811b1d123d32030c10f014611642698c2719020efc0308632829b32442e140a3821e028c0a680a5036e1e1c6ae41b7a9b60e620a6c0a5278633ea07bc003000a48ba051c10f01ee0f1c05a828b077605340db80c50146050c0ad84910bb60f4c3e087c30f921dc43a78785064209348a180fd02f21cea126c7871aa10706017807720ea3cbc0e0801b01262e2452d40a3851603140a680f7036e2d3401783bb078e02d4a2d845901b6203c7a4808d0922176c1e987c30e9e028c02c81e503fa11342049049097507f685882808147203c126804b019e2d34245802f040a070400d81fd074616d42d785b91e060ee425c939d089a141404986f1014625b44a189331316247c328826f06460c940f881e7200112468868dbc83fb01d45af41c1835a37040fe41b785160f1c22c84fd07761c320a6c28b01ee012c22c87211012050c0a6942f0d2105361dd83c7016a116427e814d0f7e1eec0db8403074616bc2dc81c1079106de0db8dbb1a021244734428b9e5603dc345828b02623ebc419428b913e1f0c3e6828a8d1703dc1e380b5029a1f043df87c320a61d3c9398d031a02422c1de84370d15070637887011e5a1c420a6d4ab27ae070473440a990121c8402584a70152301a07bd37301ee053422c8691827615fc067877489b3538c1d1442b83a225d20a6c04b285e05321ddc459078e0eea0a6c0db029a00bc025872116f2077e8e2804b28b610aa0a6c0f7078e116447184fd019e21640638c3881ef036c07b802f260e203207bc45910620f1c07b857b0c06176c0258459029244d426c84511e92023458b87e9105e52341498b9103be053409883370cda27fca8b88be89b305240259135078e15ec30185db08b205f437884d90d2620dc3648127238a1a44935860f1eb520de37884fb155503de07b883388b220c60b98fa0905f297c809480d8096516c390880916f2053c215d28f29c60a4c1d18f8d03b903de07b8d03085639ba2efcb5302f903de025913528b611641e380db0bbe1144781929d074610242608f49011a2c5c64880f7291a00448098b91071629344ff8605029b13c40a645df88b21ee42ef93c317311ee602591350292049c8e2869124d63c6c0ef948d01e600446b1469180960e8c07acf8d0822114c07a45df811a1ee49e18d00895f0f1c2e285df07910eee26d8ada83830f1c2e285df02f9043e08784af1e56029461581c1078e02d440641c1985651440e08c410776036c4068691021a10ec5728827157644442e285f907e2327426c89c2904f088463341c198560f1c3c783bb08b20704406c22919310706093905d02920d740cd84fb0d6e17e465e81c08f1f30ac348c22519090eee78e8c9b28a20eea257cf2b1026043c06d84af0d2220240a1878f186a4274625478f901a134c941878e901b0efc61085cf1e291fce619803718451e3e3098716895f043c257855d82b62022257c0db0aba1a449e183bf095e30c461184370b9e0fe408a89c28eef056c6e38fc28abb157461a469188b24c1c98a87211012050c2d984030d2232cc5898c4a8d234c1c98a880908b239ec3488721052a16cc3bb8779882212b430f8623221d1dde1df8459262a4c1c3908e7b052a16cc5af84031012050c1b1829300960f1c3c793c709a61044256861f07c60ee405791110ace1ddc00d83811ae613ec34c80fd0ef21efca2147798f763eec0db8c468d231a4461a8225191d1a460259457262a0b641b1930708b20efc09f86910fe6089c1148c288d23116439082950b66100c404814309a61a4461f877900191a4634884108fe72bd461947d98fb22cb23cdc7c126f51a2e00491d28abb4b2c65942eda72235cc29291588367033c0618844821f3cac08781b301b61574176406b8d1601aa3c7c721262a14622aec1b30aba44344048c170f821dc439d4775818a211239cc0c719c115761e380db0366157422c84fd16e61c3606780c510b11a6618882bb033d15769838e7b052a11642ca93150e4216cc20886230c3e2024256855d0af6443a2d9c04b07461466935929d0a3115762ca93071cf620240a18295077e100c7c684110c460f8c2d98699023e1574946469988b24c1c73d804b0e420a4c14a83c7222249ac3bb93c700360e046b98f9f24ed16ce9838595009639ec14a841107c6188c3088f8d08b24c543908293078e16cc888926b0eee4f1c00d83811ae63e7c27d866511ce23ac2a588e48d2318441f1868da2220a24221465b8a5e0e8c2018b208abb)) (q (ReplayFast.packedGroup 6 0x112c10883b902ae1de41d183750a1e07242bc837d02a1046e0d283af07961f048298f9d065d02be0258e7b07361c84404829506c61de41d1929d24d60ee430e80af023506961df94e68237384c09a92b908de1a62020c0db013e516c020811b034a06de85486750d7a14a40db943d2b6a0a120d2d45b013e0bdc06781a5081e34dc67a81ed27c22cec6678d3f07be04bc10f8d1285ef12f443386b50bf20d5c2f141a5a8b60f1c0d2844b0772484c17b8503095e26ec1a793a30e0d0bde0d2945b08960ee490993f50d6a17e41ef80fd0b9e0c741e987c10f861f243b2874f0f0a422c002879719a633a40638ff716ba0bd44c441a5a8b60f1c17b86c104c20ee42b992130902140c2fc8d7306be14941f682910dde0b7c0d2873687db19ac143873722120c4a17bc5cf063a516c09c83df05ee2d4c33d43df8d6a17e41ab848702a2552c2238d7486af0ffc1fe921321d6147c88b431d99be33c406383208237516c02580db1cf64c5414a81b706f6024c158811b172e344a08dc0db28b639ec0db811a85ef33dc10f87dc85631b0409a90848127012c1fe80930822006c1bf92de85171ad42fc84f70edd06de01881f91365046e06d8e7b06c6012ca2b811b0b9e12f426384df19e234e40f685f912d2225a08dd59f0b9e0f4c3e187cd0e9e1f1c4028721047a012c062805903a24e1a020cd3b0b9e34d406d804119c2133c1e98b530f921e143e187cd0e9e1f1c4028b371666567c025873900b207c40e885a90ada1b642d2823d101e050c81e817f02260c743c89064808334ec2e78d35009639ec98a839b10120a541498363199a33cc3bc856d0882046c1d188010a861b4c30e8d3d043e02bc27b8041026a1a6204fc1b70482027a0b6c2f70795027e22283b9260e012c04f84e1018e033c7ce8f5f26ba1d6c0a185a10e9e1f3440784e920824a74215409fa60e516c6fa816d24a2027c3e0822520a6010440a88af02b608420dbd307036e090622283b928b6484c120424383da2cea120c571088a516c025872110124a741d18409095243ac35d8480836f11141dc8567009634ec6708739077e173c27083d30f8e1f0c3e488050e9e1f343c2805903a2169411e880f0286056c0bc80ff199905b62e18dac800f028c06d82290af6012c145959f06ae00c41cd8007081e13849ed87c90f0a06dc1d18375003620241ba80c71a6e00c40a190d928f205fc81e879d067e03f408983b91a26143c18b86ad0af1001e2bd839b00960f1c01b85690b96337c5808b052552131c3e087c70f7e1f0c40287450e9e1f340db83a30a5e37242d4824304821b5c84580c51fb6001c01a82b1087a12541ef816c836f00c4854945b00963e34a7b9003036e0ee21cdc031009639ec3908809052a1de41d18375253a006c3ce83b886af0a2c1e3835707da00dc1cd43ed8446334a1abce7b052a0d5c1cdc22319e90d5e2e588090af61de41cd88050f8e4aa41ab428b8af6516c0259307088a0ee42b3828b00620fec20784e1018e176c1e987c10f861fe43e6842d08060fb2216c431085a197c1f88d3f09d249021fdc28b006211141dc857b00960fec1f6c3a306ea4a74ad4850f0036203c152857902b60fb21fdd307078e00dc145945b0096100c1f0cb051602172c22283b90ace4f243e087bf0f861fe43b2874f0f9a422c0628fdb000e0ac41ef9513044e1a3c1f084bd248228d41f880fd19190f86338842d086207441fd83e10cbe1edc35043df8a2e156480e83f1085d0a2e983828b19ea103c27080c70bb60c869ba832085174c1c1e3803727922c2c66941b78af2187cac240a3a8b6036c30480a3036e514c1ef828b16e6127c1e580310a521f0482988150afe25bc404941d02b2055c8239563136d127ea298b7307961f048298815044204446d4428b9dae37a414585cf26b90f7e0db80a3262a20240a1849f07be3b444d28d8e893f1c8473d836305260a5498a81b70146012c3a385130b662d7c00d8721262a16cc20188090286514c20886110c3e188c1f180af24d64f1c1c0849f044238bc7068d56893f0f1c7cf84c71ae6003409f868c836f028ca2d804b260e06dc04f8531093e3b5a298c03107261a2a24fc3bf25a637a20dbd307014606dc6f587811c6506de98383bf04424b4c6d440a3878e34c469787011a5a124c0db8cef222214a41f880a307be337427e80c707a61f0c5a9874f0f9a34cc02c84330bf2156455143df8a524444018945b1cf64c5439081f90b66035c73341b78e02124c0f683df036e4c2466e43df8e02124c698856d1a5a39ec98a8721052a332422085b3080620240a18721047a07b40108d2d077e2c94594804b0146200436c86d7018a104424f83df0fce1f8c402874f0f9a169402b84310a6e14c401a865c8e03516c02593070726337427080c709260f4c3e4875500b20c840f28cef00621a2e888852910062ffc1ba89d48ca3176c1e9460984520f1c698803719ba4c1c98a8d2d1992110440481431a5a172c1df80a325521f1c3df88050f7635822e1c0c5057916e69989464874319641d045a18b9e168226dc5290d7a2abc65e43238d6a11342c9858f28c60c8c24384cd81fa1822191c323242512be2e7959c8927173c69844918d8222b4281832485af0b5c0264325864a290216bd3f505ae0ffc1fe8287052e447cada4485a212) (q (ReplayFast.packedGroup 6 0x121435b85f9157235ca084d569021230820b4c161016e4b7a053c24924c101862b690e2808346640bc4009809620244e580b715964362003c1691e5e001c0048c6300c231ec0b4802f056a0104004800700c231ec0b48f3318a200bc15a80a7011905a60038009184e0f1c0b480b5045231fa0b4c0070012029463b806118f6036c0b4817f18fe08a46134169800e002461380af8442318a004cf2b001102a61b880d1128d029e06780ae8013001c0b480a900120f1c05a80a519f608a47284009878e516c05a80db0012340c0b690a901ee39a495f83bd0f82414c40a92d3009a029c6de416d878e02d43cc400984520022053d4c90896029a004d45b0096036c2ed82230ad6339c85480f71a020ef495484c70f7e1f0c3a787cd1fb6031484581d10012474ca20843519820ee480587210b6a02442d694c9019e260a07bd45b00964954390937d0b6a2752054c00701ee02a41e380a519f608a487c8e508153036c003816901ee05fc054816d02e505fea2d804b215200c48888675242643ac1dc94f701631e7414a82a101622f520b9c3c71cde3c843018e690bbe4caa0b6c03128b6012c85480db088a1c841dc929d0746102441791591a0639bc1df92d3178a36f40fe81350d023e12054c00702d203dc85483c70af6176c30180a902fa1bc445a40a98452012c0b480f7000e1c8422283b9253a0e8c204840301b6516c11e85db00c234141df93c90f8e201484786cf11260f8494780a9018e13848b5885881ef05a400380f7014a33ec05282211bf903de0b682f901ee381c1068e6a81ef05cca2d80db077e03dc2e783cd0f82414c40a80fd02fe1b04442417f8a7646e42434173878e3814301824302f903de67380f71a0105b617c80db0482381406282bd1cdd05a6030800719fe05a41e380b50452398a0b4c00700c233fc0528e4d1cca0efc0b4816d1cc649443e087c320a61d3c40a817f25a604740b98db90f7202320bfccff102a03f48888bad01b635c4969902d1fb604740b98fb303ca07d4046416d800e018443b4169800e01844418cfe81ef131c0628168800f3cac003409388823a72003c007012603dc05283c71856326487c8826823708a461a40f7814a03761148c2a81273cac04940af84f60b8a049c8130125029e048900a8127036c0308007014e03dc049945b036e03740578221218d02bea2d81b7078e0efc12080af18ca1b0413083b924260bdc25e8632812703dc06e804b28b64c549838e7b036e0dec14a80930562319207bc0dd023603dc65b83bf23b5046e06e80f7260e0e6c1108c6e81ef08a406ecad101ba30cc61a80f7184606dc612804b048230c410893e118424fd410f8c2881ef15b456885cf00964c549838c2118621104263828b10021b4c61b40dd986a0f1c2bd87f3260e0e6c1118c24815f03f42488c52814f204c6178cad077e029c9698c58814f4c1c98a8ca9101207a4622409f83da24ca020c28907fe1912003cf2b000d00d6a6180dc800f036c0308007006a02941e380b510263edc1d6800f04523aac5ee8d4d2a8500d60038061006a0f1c40980db014a2c6c1a38ceb078e02d405282231a3900d61e380b51a5e176c125804119ba029468c880f02862c94594859509c2031c1e987c30f921f143a7878500b205e40bf81e703e2027c69684fd077a03dc01a8245141a24e42f98f231a66197c5074035806a101c053409f8496203c0ad857e80830f1c05a8d2f102647bc68c87431a59001e03080db000e010404f80af020e046c1e390f9014a506c3c08e208237041c052941b0fd63ada057c3c7023643e405280af02da3acc710820d83da4f0495f416d815e02940b692bf0f82414c40a89a301fa1b041ae946505ae0c5a0b6c0a50b86387208dc3c720d602941d6811b006205b495f87c120a6205402681970bfe0d2c1148eb90b424d0a0b6c0a504523ac208dc0a52a85027e020809f02360f1c87c8107014a33ac1bc8d1e82d3173c190411b82360f1c87c8cf5219602bc69b8bcd1a8a1ec208dc0db014a0f1c87c8ceb03da173c58d83ad018a02bc68d84c70516348432f86d3023649bc466411b93ca255c5c89286815f4764856906c813f0f1c04f8107014a347401b8d1e813f103402080af00620f1c1d6906b20c60e149a393b9013e347473a8d34813f00c41e383ad070a0fc483585cb0236027c0b683f5097a05a20b6c5cb251600e41bb8569199650e429a801f01161ea4106895a8237172c2b483c7075a346c95484c7018a1efc3e187cd284e348460e8197106a46bc66240afa0d602bc68e8b3f19e502be1b385cb2516146a051c4051691027e9458b3080830f1c02080a504523aac11090f91c3501061e38d191a62124c020809f21f233ba04fcb3f1a310106a1c87af100a0f1c49e8d2f02d215a479a8769047a5084696848d10f1001e03080db0146001c04f8041015e046ca2d81b704de0c740b6844d0d550c761de8e390f0237c2137c04b28b606dc10883bf02da12f4226826f05ef1b041ca416d878e012ca2d821102da0bdc28184cd246d0bde2fc8322850b203c152949684230ffc1fe921321d60ee428f81a588e60eea08dd45b036e012c73d9315052a0dec04982b10e160efc2e78398815f02bc0d2945b00960ebc1e587c10f86414c3a7881501fa031408d92f100b200c40f282b3115e) (ReplayFast.packedGroup 6 0x2c8a106c039042507662e6915483a31b9c55841c18bfa3fb20ccc301009e00bc989817d9ae22f9a0bdc02f073e3cc2083c65f03da147402b87490ac90296a2d8b1a80df197c36989bc80a705dc8578098808b13dc0cd402787f20b42003c3c7004e02d4037820d020e001c0e8838e800f001c0cc820d014a01bc0bd83c70086014c01380b51b7a39447348045077a0764731406f80de4f0c083406f814a041c22c802702f60f1c00380b500de00fc68e91bb1f8a47640e0410782fa066410680a5020e009c0bd83c7016a4f9c728420d814a05ec1e38027016a001c0378f2b1a39041e0bd83c7000e06640218053004e02d40838de9008b01141d383a1005635347bc417b800e05ec0cc820d078e001c02187eb020d08ae0ad8d4312a1083610e83c7000e0664021810709c208347fc8fc501fa050c6d98650841b0664427417d800e05ee1e381990086302a087c3f904f6030c0bd4027878e001c0cc8043004e043c052820d020e4f9c729410f841a043c003802702fa029409b8d1e821f08340528007078e06640218027020e394c2f3810f201a3f4a108c6b509ee12020efc5f9222d009e052802680ab454c14483ff2591009e115820d0332173c0be8055004e3cbc1e380070086041c1df84e107a61f043e490530f0a08bc96994b71a11009e003817d041a066410883c7008647240138e3c80ab15ec02a800700560ad412090a90a5219d4ada81df17410906003802b056a08461e380070086041c1df92d3042108ae003817d078e0664021820d020e08ac1208e5109c235646a3424182fa08ac1209385033217aa120c199041a173c99587c120a60874117c3c7000e010c0838f9d19f508ae7958199041a08ac1f78e5084570f1c0038043020e54ac675822f19f507c60f882b2833300ec003417d841a06640528007007639341158d191e5e05f2115c0070076086c7264199814a3cac1068007033200ec729821b1a3d0666052820d000e066401d85cf077e0f1c0218f1d266d06661068007005608ac1208079000e00ec2e7857b077e0f1c0218f1d020e33ec675938d22221f043e387c907e21f543b288050f0a198406181150332060404e89c308d619dc5e14241800e00ec1208f2f1bfa087470f4241800e00ec67d821d1a3908ae003802b00f2001c0d7820d007608465c58cfa82db05b427d420d8816001a0fec3a7008a0e74204878b2346500a054c6030791001e003821d0151016600f902b00b107c69e3822b1e3652120bfc0d7237e1002087c0a51d1639f2054c0a501523cbc0bf40a9821e02a46338217000d05fe08780a9000e086c615410f9e56043c00380a50152351a087c10f02fe001c05280a904a600bc79782b51495077e10d8b1a82ff05fc797810e82ff043c0548007014a4dcc0bec2171c3504b60198080821f0f1c05490f9000e02a4052821b171502c694e83b881533cac0548055000e02c407bc21b186502c605881f1009602c41e380b500624444294800704a605fc390882f1ae249ac1d1840907ee42d494740b1800e086c10b8c248153001c05880f7021e3ccc05481d1075e26aa054c0f7021e04b402a945b02fa1a0c9c282dd21523ccc058800704a60f1c9be80c5019e102467c81230bce02a4566894282fb02c407b810f025a3ccca2d800703de05f40e883af135105f60038253040a07bc7998055078e4954222901f0aea4bbc8d8901b09d2031406781230bce24ca087c0070162043c0588007260e03142f381ef25c24c2ca558de881ef02c400380f70096015409681fd041a05f4108808282fb07bc12983c702fa1bc40ef4211806242a4025945b0b5e16b41d183b91f1a53dc801420d8162079c00341fd8162001c07b810f821e2da207bc0b1000e015409681e703fa42a407b41fda60e157434841d38afe074a0f3c2530f31077e10d8b3b1a7904b600387210162012c12983c716f2404c30185ee8163012ca2d8055000e094c1e380b503ce077c01780b10b2e14a488889f71ae207a41d183e311fe2ffa058c00704a60f1c05a81fd005e0acc025945b042202c41d18f8d025a484c1fe83b9082212b48e28086825b00bc025801b28b64bbc1069133025a3702058d45b03fa00bc02587f100360904977921301620ee2120c02f0566516c8998f1b220e04b609682848423001c129820503de0f1c05a81fd09fa2dcc06780c5125907f6017880c83bf079c0ef81f1878e001c12980b5006234420f4c3751dda07220efc1e700aa07c40038253040a07bc1e380b5009607f40f480810e422de4a72928f238a077c0b0829322d60dfc9fa8283012f21244468097110d07f6a2d8007036e179c0fe9213077211b42398475064907f60038253040a07bc02581fd278e0e8c7c694c901063e341e380b5238a1044308861f088e4e741068381042213dc302866513fd08462408b1d0d6a0d3c14482c313ae0b9c4e9420d8716475400d41fd878e001c1298721016a4a7478d84ea83e3001c0f785e709a626a20f4c3c709fa2dcc44841e79e560e4c1e380b50096516c003805504a61c840f3803102fe14a4888882f1ae249ac1d1840917fd079e02a81e7078e001c05a821b042e33d20f3c241000e06dc00385d7077e012c60b87c70f8620143e6865b28f5043e269810e83a3094c1e385c50bd20f3a0dbc25308b905ce0ea8a0882db)))) (q (q (ReplayFast.packedGroup 6 0x86c01690e90a7a13ac19085350ba208fc2b680018d220bfc00087fc805b086c06780270186043c79584eb03a608fc0ad84b1005a212a087c0270186033c3c0402d98ea5232013c00b0436133c01790e900ea0b5c0928716801717a40f4822f21d200b40f4842d004a0eec26b80270fae1d9c1fc80c3021e0af43e9842b0ad21a6c16880cf08c604841bc800b27660ef422886cb077210c44b241e9805a17a4119402d8bd2086411790e904320eec06185e9045e0094168801f005a0c0417a9076805b0b44061840700961ddc01682f50a5244444fb8d7103d23f6c1d181e507c619823bbc21f057917a603881410bd20eec01184d71f3a4b2c94d875b077a10ec3b3877706f117a611880248503465c1804059902a0164406894907f5016640a8059050217a410e8949045d17a64a484e0850301640fac21b045210b202cc81500b207d44a4804309a644446b880d7227208bc10985e902920eb401891110a52012c407882f24d62f8c14045e983de17a20fac949045e036610b824480b3010c02c83cb018a0fe408f899d24e5016640a8835043606f43df8407003a03141fc811f222235c432283bd02a603641bc812703ea32440f2808900b1036606c87c6906b086c11082bc8433086401248339e560fea119cf2b004a08cc2704815804a2054797853b1063086411740e181160384107482184320b4240ac025102a086415e4815843e0092406c21b081d073682f81cc8ff30bdc293831c8fe715bc53189548fe32bb457784c119611fae0958ff888b7257c22d47e994a223023f3d1b703c11f8e1f881e08d3f17b42b785bb0d3e2f6a092c1ef02491f6695d83228d2b1a5434d83ee8f9335f45b18eaa8853224444c8423083a10a4446888f280221223e3c47706f11f1623b837a8bd313341fd85970bd11f0e30895188a4f49cc34984d50a4d1f060628ab28f7f010c16847bb80860f3a3dcd02122951e8634987a08f6f27ec7948aa88f4323b49d188ea8ce315ac338479ba69229c22f4c3f9018a17a23cbc0c518c11e2e3498ce48b031a4c2c047878ade129c1dc47858bf651320bac3e502e9122605a88210d6a13cc828837d091105c6061890282cb059448181711321174e4d683b885eb135c1fc81150e9a1d443ea87651fba11ac04e82f520f105d698685d3080105c605e817502e11c063808a6e8873138c26b8cae82e324744e3817113250bc6167802483030fe408a84d701864a6c17892730e7a10e43ae81af1fba3c4c5b08181178611aa3c0c4fd10b21de626584d707d9104e273844508264dfa3bac9211232106448d476f880a0e423a4c34b09c61d1e32f89788043176401045818bb2160239fc3f9022a030c39f47438cb62b1a39fd5672192471a380c69b0d261c02218cd71234d0e461c887ad0f9e10c239ec22109211cee1d28c548e73171c4794737a8723aaa394c4e309ae0fba1e8c3a507a20e0c909919c8e23030c488417d874a4c4c0be83868e1b2174383c85307aa2162380cd0f0fb91b663ea934f06251b5e107839880d31654034412182421aaa0a6c55d02991ab61bb8a068d57007c90644db9532136a350c3c123b9150624585408d330edc8674691878626fa14dc29305351a36229930e8d173c1405a43d787ae02d2341cd15016919f677b80b48bdb17b405a467b9f5a1e8233bc3ff15b919c61e08bd88cc3527c5ff465d8062353232dc6810d85194626a830a839b072488981cc8c8b49fc3e987d70c8a46b2324c4550fd119163b3800b013518ce29a90d088c710ec10791a508c50bee39e82fb0e7d180e2b486028c1330c468d88191a69028e5e683f9018a12fc05146059c62015a301c69314a917be06187288bd3022c02c45e78bee41fa2f1c1d9186d013e1d290630062013c989852307c610442efc2a50a86258a2edd0810baf291c17587dc8b9f17ec9df41078dce262a010c021020d172e2e38c328b87173484645b5984e19f467d4007800e2272132c00704c916ce00386488b5f001ca1b45a9800e2c222d2c0071709168600393628b2f001c5a34565800e21fa2acc00710d514ee00395588a6f001c5734531800e3b2a297c00715d1146e0038b548a27001c5f8450f800e2fa2012c007004913ee0038b1e89d7001c69444e1800e349a26fc0071bc5134e0038c2c899f001c66d44cd800e331a263c0071a5512be0038bf8893f001c5fa4495800e2dba249c007194512460038e28890b001c751444d800e3b1221ec0071d9910be0038de0885b001c72d442b800e3972207c0071cad10360038ba68817001c5d14407800e2ea21fdc0071a450fde0038ebe87df001c76143ed800e3af21f0c0071a490f7e0038ec887a7001c6ef43cf800e32821e6c0071d8d0f2e0038ca4878f001c76043bf800e3b3a1dec0071cb10eee0038db6875f001c6f243a1800e37721cfc0071b0d0e760038d888737001c6aa4399800e36121cac0071b050e3e0038c4286f7001c6bb4379800e357a1abc0071d490cbe0038ea0864b001c6494323800e3862190c0071a2d0c760038e9e8603001c72542f9800e2f4a17bc0071d4d0b9e0038c9e85c7001c65342d7800e315a168c00718f10b0e0038e26857b001c6ff42b5800e38b2145c00718d10a0e0038da684df001c7124245800e33b2121c0071c5509060038b8c845f001c67e4213800e) (q (ReplayFast.packedGroup 6 0xa6014805d05821e7c20742c1807601760148c7b05ce01747848cab0582325414d85950a8e14d46f98caf0cbe0c7455286791e3231ac28e8aa0863b32bc1738439099231641368ca880bb0b0464a837b195200a463d840505ce250418e8cab053616542a385350b8e01740fb437b863a32ac1608c95005231ec173829b0b2a13bc2768caf0b92151c29a8c5905ce033c061898307aa254a18ec31d1e5630ba18ec31d19520b044a082c1192a00a463d840505361654197c5470a6a237218ec2c1005231ec14d85950a8e0b9c0148c7b2ad60c72194cf291e5a09a218eccaf005231ec17385fb0582325429a85cd0cbe088455e867920890b06173802918f60b042e78caa85a70a6c93d904702ae13fc0fc894e85833cac1148c2e84ab10147a39148836f0f5452c40c9871a122c2658405177e2a2402ec3d5152500a62e8805d063a09542ca90e904360fec7ef80c9005221941d48d1929e614d43f68894819343a40db405d863a017410d90e9103d01961fb82351065017610d85950fda00fc87483fb16f22cac7ef8fc5164e094c064888908ba00a402e8b9d00c9032601f859521d23f7c5938b2b16f207ac677802900ca4d9468c94f30a6a22dc47980c9058217dc169431d9e56086c61742cf859e0ee217ac32903521484105853f0ec20722176c535192d0b762b485c70ed10b3e5b8828109650b3630f844f05022dd42594281889e1d4a13ec6230af2273a137c43b1d0230620a6c569029908ce340957083fb134424c414d8b92424a090c5690b8e2202016d213271d002e005802d1e560f1c09083fb029a00ec17380c5063a4abc3c6826e82430fec01d82e70a1e0f1c12980db009603140909315019e0e8401b83f7046600940fe83a109fa1de4110826f222214a46b983ef279a1d1a119c22507f504861fd8121029b08a41fb412180760b9c1fd8395009a0314090813b019e0e840a68025044209bc2948d730a0a1ca4487414d85c20b3c16e89068243022c01d82e7260e20241f6814323061dcc3b386ab07e24444110826e808314c449e8484805b3cac005802d029a086402080e102420074915875b0e9e41dc1ab80370909086626784e1006e13aa020c04b0082002a0b6c03b092600dc1e5414d805a05340cd8121245a03820a6c14d005a094c06d804b28b605b426780c309ae0fe408a8219046607f6a428f03049207f2119c4eb0076033c27e83e112ba035c404924312f61b4c26385f90d6e42aa0b6c04b0083053401d816d0232030c02083cb07f2008c322942f079d086601d80cf00960504487890b09fa035c0ad9485216e483a020c16d0186046426b804b24561d747ee804083fb07f428282ed253a2f8c98841fd8726516c4a8832d08120bb4374416d80960534016803b09be0b5c00e83f9023e0314322942f07a50536016814d01c204840b6819b89d624f41904121807604820b6c01d24561d6c91487c4829b00b42bf803b029a133c26980c3099a135c1fc801f06c1053601d814d05ae0e3c1fc80c30046135c1b0414d829a135c91580c70eba3f748cb414d88ee1c5a090c3cb127a0c92070c4df127a28f206fc3d3079a3a64197405989ae3be2016c03b005a038406f9315024e417402c84e109d6134c1f08875064101660a680590452048206fc35d04a6036c01d80df2842054c9838c75049205b427584d3099a0db4190416d829a047c02c81fd04520e7a06fc03b01be134c2668597118e0f8206fc03b01be0536114849281bf047c2d780df029a113419786d70ec62f1c1e6414d87f249fc4e287d7087e0dea06fc01d023e20240a1819b07f203143228059845214c2016c0e106ba00b40a48127029a0162016c0e1007605b427584d3099a165c21d808b041e1d8c7798efd01be050c4048321179a00b20b6c03b02da4c1c90d803304320f2c1c783250ada10ec1bb83c30f2a4fba10cd21b002e003ca10824902a631d48ec9307007608641d682212272090a10cc11f06ba094c06d80c503fa146c1bd91050f1a300c1cd41fd87f210ec10787630ece1dac77987d70f7a405423482f9059a08843479105062609fc191416d823e00ec0fe814310121e240b683cb079e0c941fc856d030105b60b683cd14260d5a0b6c5af02da1b5c197876b0f7907f60fe83cb071e0f3c93f856d078a43f20fec5af033605b4437839c833716bc36b8d6d073105b600e816c81c300ec01280e1262a053411284d30642028c1f0414da842486c124801502990386012803b044a134c07084cc82db0fe4062864482431134303848480b305b40cd402d87c250e49838320804f089410f82448017002c013840f042e3cbc1374027901a0fea005c0590016009c01683bb085a135c1fc8115018607a40fe837902563fe40678121121d07f6215843b0116521c1b08c870fa6007c1de8bc705a207f418041e9845208ba0c0c3772431049683b87550f7900b602c800b005a06043f58059004e049410e810e83033cac0138125043a135c1cf861309c1049610e842e8243242c6cc84fc821f060427040758436133a013c02708560eec08a807521d208bc011853d060216941e180730eae1d6c77e8767248a09f203ac027077604541fc84d700160b4400f810f005e01d41bc843b1769043e1dd822f0232135c16880c724561d6c3ae874f1fba41dc1404027804e) (ReplayFast.packedGroup 6 0x308c0fd8c5b05fe317c16b817b18aa061c4a0939a83f70b5c17f8c5f1e56308c0fd8c591cfe495456c8ad70a7a484c2c28e848a7b0b5c17f8c5f1e56308c0fd8c59264a0e9427382cd088a476462e827d043a3f546289409059d0dee0ad8fe909620214199837a896f11440ad84b685ff0bfc62e853d285109a69198083063a021473682688a7f1bc434985d90cbe19943a1453d9e5e308c97c82ff8d1614a489f82ff18a114867958c2285ff085c62741fb9ace0b5c97c811f08b201c4ab58c6105ae0a6c2fd8595277e31542a385cd0cbe14d44d88abd1e5219b4a0781408007000c62a845f05ad000e97c82d70b2a000c9658c5b072607ec58883948007020c042803302863c5c3d490530ee24b2c62d811f02b601cc38b8003252907ee29a82d7047a07ec1d9843b0e2e50bc196803309da0bfc2e68c6083f714d408f838d0b2a53cc43981fb065a12f494d41fb88b207ea1cac6e902be0e5228ec8ef119a0f5447d451b8a6a168a288d1470939010e01d80428a1f1eec01d83ce84d317d4134450d83de04c227dc01f018a18120bec65d02f907c61d2804b006207c483144ef8e9204c226cc3c1078a394a262ccb11c6e3ac43c68edc8957333469a8c331a7a34ec74a8d1c89332d145988b1b02422b4223bc051019d11a6a2d91b88357005c0d5861884ab0f0412a446386762f6a1e4d39d05be0cd404343c7a4861bbc1cac33b01090dae6bc8d91105a364a17cc04b09b10bde30c804702c21e9a174c02919590ace2a28698839b10dc5ac416d8cb61e6a0aec63f0cb504de1e0876e821f4f349d18e8480ab073401d810f00aa02d40fa40558566015204dc535122101560e6800b00aa00ec087816d004a0f1c09b4055839a00ec005810f00e201541f8816301fe0ba4159840706f2022c061802301361d8c779868902ba0ef2159c21b021d05762d381f4826f00ec0fa410f839a05b401282b3001604dc27d82b3039a00ec1178213001601540b6802507fa0ffc087837d2b6a0572087c1cd00aa0acc005802b09f613ac01d822f04263e5c28b82f709c2484c89c810f24aa091419085d103d62eac1f042f785ee0732159c2b31e56091405a822309c10ace79782b285ef00ec10e822e856702d40e6803b02cd07361ce81cd092605b40129289072907a63218586839b07341458f2b0442134a0e6c16d004a0e74360852f0a6e4444909903282db07a40b680b50732124a0b6c21f03d20a2c018839d215214bc29b82e105663cac0b691110cea14a40e642b383d22082154d45b05f107a601d8f2b035b0894418410fa4aa0aca072c4c50d12051447440b99f22211202acf2b00a901961fc8d9e80ab02e4888805500760394032840e81cb02e4888810f043a0392087c03b0086043c2164167845e057610e84e0821f043c21740e5807607a421640b98076015400580b521d21e6202ac2e9005600ec02192c9277a039414a82a105520154091834b06e602e485491110a46400c0ae83b92012059c0d6415d852a00ec02182a106e6048c0ae86ed0a06118a0aec2a9054a0a8414a849881730a5401d804305420dcc015834b02460a94154851705d202e424c803b0246010c3768503015a0bdc09883df056a13bc1df40b9852a00ec02182a106e60a94015803f016a05740438dc1017211a40d6c3c90a062f6c056415d854a370486c4055835a02d437880e5055200ac96482e90076010c01f80550d7201b43b683c90c9a0aa415282a1052a42a42919003077216b42bb9009010e023ca0c867a80ab039415081ad05b602d4378803b1fbe01542d685b7079205747e640558076039414a804305420dac15482e90772452c224844725823cac02a8139000d06b637880e5054a00ac964803b08ee13a405491110a3e12ac0d690d90a2112ae01d91c488ef1bc407282a9054a0a8414a92c905d200ec23b80a9093347146a044778d6a4c82151d533246903968e6802b259200ec01f847701ca1bc4091834b092e020401d80430de20dc42d98a45145a0a8c2118a3a854700ec02186f106e2140c2558445148e1a0431e91030d89039623b8025277a4b24174803b008612647e2850f082a0584225868d0a1a146c88886b50a3e149402a848701ca0bac15190ea8a3700fc225803b0086143c01292c907921c2439582db090e0bac071918900a9143601f844b239200ac96482e91376120c35286b10d6a038c28686290a2608a4109450f82b61114274848321d204e2277c5d10db512667e2803b026200ac9de834b0246010c23b85b306e2126421e85dd145a291420c8423146e35a451d4499a222085c15a44778076010c7e28499026e11dc259c6b900da480c0b0449980761bc424b865f0931125e38a80b5092d126601586f1069600ec378812311ed125e2f285d9085911de263821b026103fe07f804d099d11a622283b9247612ec27485b705021ba2231c0ad015103fe07f804d0999117645888bb083222ca227c431087f233c470842710ad10c621888d708422152218c41b0832217a1f7cc8b0d110fb61fc8360879b1b4c1e284d122b90f1e9fa84970896101c8dc4059a4561d747ee805886af00dc1ab43a987a600dc1e6439d87320b9c24943999e560e5611484d286f704ac16d84b0863b41d41258e97102622a47d842e7816a002a160c9890de6261a02ec6e71539))) (q (ReplayFast.packedGroup 6 0x592046c0551882032c624808d189a138c32f81990bea061c62585350b0e311c0d5873f188906ae273810f154906666208055011a313432f80cb1892176414d8199188a39fc6238941080a095454d824b065106660468c4d0e7e3122065c08d189a01540b18f2b01963084026821b187a0a6c89f85fb18964efc2e68c410a8e14d409d89b0811b01540d58199187a0a6c2fe94091be64efc62284ed188e25041348c490a5235cc0464269988209547db80330ce109566208c4b0a8e09362e3852c835706ac0cc8c3c8357015456a8ad302c60a6c2fe8df3277e13b46208941188e10140d5832f189506ae12582688333086c0b2cf2b1841032e02a8f2b184206640b294090195066656a8ad3222214a42d392132a7a02320b2cf2b1842015461d81650bf608b461e4165989a01540b88c4b0356139c623816518821b4c25e8198835730ec02a8f09187a08142ea81eb09c627ea0b8c05f009d04261bb83c12431040e0a283ee811b004c0bd8f2b021206ac09c8165009e033c12a808d1e120a6c25e8547049a05c40818c2b19360f148ae83b30186166c488424d99660bb438841719882312c29a8710811b05ec0848255019e04e4143824d0c6235bc0468171186232cc2e883b282e305c41188c2082e305140b84287811a0d0412acc3f001a397c642408d98fa30f463b810301190936067890902f506ae79581390bf617dc1b88a7a82cb013c009817b1e56012c1d28351139a516c96f824d277e03342fd85f703560f4499483ff07fa484c2348f410822452c22484ad08ea11cc14a8b4b010e0a1c0b2939f02130424ab48c288357160c0d5424d874a013c96f825507720f6c1d2858326520f8c1264255809e0e9496f835100260edc1f481ab049a4ca2057c21b015d09362088d710bbd06aea2d851f1e36177c2a1861b101e0a7c4aa8160809f004c79585ed227e15bc7858a63009e06ac1d289cd25be0f5c10283e9049a115c3068411052a19ac2bf813b11e109361d292df07d211249ec93050c5d06ae02785ed0ade298c785801302f606ac2248447046e445c244911f01fa2b4c5718e5f15d908de34f868a8357004c0278f0b14ce320c2b785ed109a1a1c83985ed0d16495c34f87230e3e4bca027c67d009e1a2c2f687f307023eb2027c683097a44fc785813d08a610d42f6856f0af600cc02787f30fe216ec57180678d9e0952027c00f0bda15bc5a18f0b02ea0e2a009cb0d08be09b400985ed1e160acc92d8c8324f6003c027401380262c341368cb50cbe3cac618845f19660bb42e680670bf60a6c2a38abd044a3ca4336940f0019019e7958c31043631f2009c01324f6052400a808500ce23e407d81270499019e586845f0916004c0a48bbb212e49ec007804f0092151c29080670356021423183b708a6446c0d1838b09820e2406d41ab95f62b9457b85cd0a59019e84b82e90292021493d8049002a2c342fd84670356019c12841a3876e425c0ba404f8bda15bc785869f08a6068a009c48b00261274009845f161a013c29082e9009a06ac23383dd097a128c64e8cbb21220fc4888823718e5128e34b8fa9046e1f6c3eb87df0f9a128c6388c9b0fc64442251c6d321cd119e2fd81870b8a122c4a084bf08ce32742c28cba88cf12fc34b8fa90fb61f7c2338c8106861c72233c6d30e36168c63b41ab990a1f742cb8c8e8027122c586925b0bda1b9c0098afb15ee132429e4013a4b617b422f81870bf6033427a818108ce1124223911f0716004c5c981ab2005119e1a7848083571aeca15848083030ffc1fe81e921d606ac5c9404f894606042458b0d08be250423385950052013c373925b09ea17ecaa8813088cf119c63d8c810bda496a0c0c4a3091611640c0845f08ce320424ec49d1e15119e2458941161a44fc1ae85fb04d632ec3738c9b1e52101432f8a3915361c0c54f4181878a16542518521009a013c23391110ada0fc40c045a38262165e25f858688cf0ddc1e28437015e3c242fd84bd08ce28fa2c3c6d30331013e22f859509162c343738521104e1654245804f0cf2327463b85cd0cbe1b4c2fd8ac88947128c10d8520830301340c043898b0e32ec64d85e50711161e2e8852d22aa32722c2c535080a2a241ea81f68a7b1b4c28ec5c50a3914865868f2b186a30dc36984c908be066461544a3891617b4785925b093b320c159c5ed161a41d49df82b28767058c0888d8a854b0a940238618866f14d439c432d89620cdc19642ff8992200216bc15f28bd05ee16b800303f6316c17f8c5f07660f742fb8c610da613240bd43b3800607ec62d82ff18be0b5c1d986d318c2179c62c92cb0a410ece25e817b82f60b5c17f8c5f03f6316c39d8199878a101429a8e870f5e1eb440287e5093a128c1d981431f9e16aa0bdc2d703f6316c17f8c5f02f631540cc8c610dce1b4c1ed81870a6a29b20ccc2d7000617dc1ed417b85ae000c17f936d29c9000e0bd819905fe317c0fd82d718b2000c6118c5b2806117c79883f118aa03f4848419985ae05ec62c8c5d03320f540fd8c5b086e0bfc62f8569078a0b5c2e3882b0f661eac743873a833305ec62e82d705fe317c0fd8c590006308c62d84370ad20f1456b84bf10521ecc3d58e87033231520bdcc5d05ae0bfc62f81fb18b605ec1ee907f097a318437386d30b9214720bdcc5d0452) (q (ReplayFast.packedGroup 6 0x40308f09097a17ec1ed804f18e2045c6358f2b184a0464061802307f219141b08c6d011a0e4c2768f0320ba12c40ad942f1f1e0e54639814106060c241cb8a2e80c300040378f2b015e3092000c01302f6045c02a808f009e0ba405d8f2b00c202ac00089cd185500062e8823f0ada004c0bd8535000102ee047821b00c102ae009817b00aa023c02780611e56086c61a408f802605ec02a85fb28ea045c09e8f0909fe013c174829b04a63cac06d8cbd2222273429491e10d1e1abc39686b707e24ee42b3826b05b607e40d7837702120f0c0d08ad118620aac8ab8437008e02ac04780bb028656f20d0c567022e004c0bd8055009e0ba408c81a1076a2bbca2a904716ad04261748f2b186a1aa40848cb2835f004c0bd8055139a3cac3c7413d802605ec02a85fb04a6013c784829b072613b4a3a91d90cf2117c2a380db197a444429486c7283a0aac57d8af72b5a2b9208bc01302f6015408b9409022e06bc4cd801302f601540378f2b1e12139c325813d184a31cc8638c6d0da6030c0678111079a245c097808c827b0b8409e41af80de3cac0d78c65184906be009817b00aa045c78485fb02e30bcc65e413d802605ec02a85fb0d7a2a64570411780c201bc795813d035e004c0bd8055009e3cac88890a90a5200c433a88a12272045c1ea8171242656d48a5813905ea23620b8c0611e56086c5684117802605ec02a88a10cea00c429489cd21521c4c888804f1e562a642c6915702e2164c105857315a2076c08b847f132d06be009817b00aa018403785f709e61ad439a81af222214a44508a24835f3cac09ec21b18490256795822509a5004e009839d00de0a2c29b852f222214a487c92130b2211cc234406f842e0254037822d00c101be04a806f027a06bc2fb804f18ca098614d86b727220d7c130957e812b01bc09e85f7043e06bc7958c29009e1adc10b809527220d7cabf829b04c351d42b98207058e42ea10bc06f027a13b46f98094827b01bc10f8f2b044230a409e80951e5630dc0278c350b9a2b3c56885fb0536476416b845f055630ac2a3865f281e14d47948abc827b3cac1108c3700de013c61a85cd027a30bc0d78c31086e1b4c26180950bf60a6ca0a856d047a424c40087ff0066012c3d58f17185504f609e809482e33cac2c986c1151630a209ec06f009e087c78485fb2812139c325813d02e21f7400686d30b9a4a044038f29149105c609e806f1e12139ca04804f0c9617ec79587851e3208842f18c30827b01bc0278f2b04421e0a037c21f1e560e74269852f00aa14dc012817b00de01340a494c908964fd43248011012211a488f909880df01540bd821f004a0e7405a83cb0a6e14bc0374095842e0182037c14b0a1e1b0409a80b504c202542438043275a4f3403740658d023c3a027c04f0d1615bc2f686830f0e129440485ba80c30b44030806518f605c463e8437027a013c63b8c81042b391451f4171a2d24352068c2db02b20ccc042406580c20b442f38b43212e05ec032837101a205c410a84b082e3425c0bd8c81026231f437386d3019e030c4a540659e56309c168909702f604445a18c81026255ec09780cf09ce192c06191c318f901861718c3d05a23cac613813d009a05c463d8c7706ee0b44009817b00ca31f4027814509b2018464040659e56309c01182d1002605ec588813109ba01920b8c2d1002605ec0de8adf0bce1b040b8813119020f3463e85a71d090b8e7958a8b184d0b3e3ac894d1eae0e2a119c23327b10a760f681ef1b410a1e0f681ef1bf909b61d28153888a0b3c166827d02a508565ef82db066a4dfa0a9cfd508260a84374414b82a6052c1364153a60e0a1c00581531f46052c14391d921720e520a9c2871126002a0a5c14b01b6094c14c829c829713c40a982870296002c7e886df088a0854a68930723b24c6c7ea94010c464bfc887417382e60aaa10ac2870296054c278923b0015052e0a984f1260e4764a10814b1ce60cec7ec414b89e2054ca688c7526365084143814b065209420aacd1d186633cc3c68d3a8297486c00791d9161a4c1c0aa94011faa052c1c5415585c6085498391d91fae05540e0829da842054c63a828704a10856171821502a613c4a68803106563f4485486df260e0f8c0598f75053a011c2cf432b850e002a10ac15309e20a1c0189111001611147e8838b07721b7c10a42e386520b8c90d432989e2054c91d82871be6002a171c4f102a612e4372828726ee5082143cf2b23de0a1c13680b504a90a1e90d80470096054c8034281857e0bf4175426985d60c4c012425583ea059a0e4c353039108d61138024823b0cac18182da8227044c08e8ce4841b0144063879682cb3cac69c8165044238ea0b2c3df041a05949df420d9d6a09547708235041a32d20b2c26907be09541438281046a32d4143813100e209540b2428787be17ec1148ede85032734300425584aa3b7c11482699e5e34e212acf2f1a723c2c21a856f0bda30546098683097a095494d8ed484ab4f6454042358f3e0f7a0d5c29b24c617d412585770aea1bac2a285c083330edc93d8149002a021407d83332b0105960b28ee082d30884711404385c6015402183ae82cb3ad41f58d3881970edc7c782810975023602a8163011a012c1d2880916f2373c0b4408d819631240468c3d046a) (ReplayFast.packedGroup 6 0x26e0a5829b08be374c0308deb0a8e026a0bdc16f029651cc38b801d226e083a0b7c0b30f3e052ca398071027606ca08ec03b22e102ce05980e982c24352065cbc50bd637ea059c00302f6157407491bb096e0584228815b02960ee42d680cb01663bec07d816f023a033c0cb886110a21c3c42e4197818e0002074c17b049e000c8b4816108a2056c0a583b9019602cc77d80fb05b604ac074417b82b602120b3c0c5000103a654b807b84522b0a001c0e902ce46ec0a584510456056c0018087101e011c1d68f752805000e228816122d2059c1dc8575169a056c7df8277049e01ec095802505b6089c00180fb0ab20064315416782f645a40b0816682f745a40b081f482df0c24895416181d20584005815b102105860ad8085049650bc023800f08a23efc00a827705ae07741bd8efb01f6012c019803b0002052c1dc806b177a0b6c7c786e906120c0c18384031faa3dd4067861104fa44441c5866511860b2c52381e5041a054c00e80570e963bf40b492ed22be37e20a9cd2119ee1e3469f40e9896241740748efb025e056c22880d101f5053630f827c828f4f642c5413d89ae0fb208dc11b12fe04d64be854f1301046e313842708362a4208bcbdb148d041e7918106821319e42cc928081ef007407ad43921ca41da078c791069103760a18058819301b409786bf1a0e02445df86cc815705240b740958222243a047c8b90f31013e19a80f102c100a6306956e8007056c7c440019e56000c0148c27043a0002014c229000300040018c7f1e5603da001c0010006124c0278cab0052023404740298002000c249804f195600a40468cb71932502465c8cb10992161a046c5f501b9013e00080030926013c22f8c9880c32ef414d85f500c1013e1c680030002023465884930536013c2fa831d00c3092c0308084809f0004001838d009e124a046c0010006023465b80010006124c125808502863edc0198813193217d41ee84bd05921a82046c4370002000c0148215193100a6000800308be124a001c003073a117c014808d0156025411c90c6812b0234001839d05360252055c029011a000c1ce829b1e5630d404ac5f504965052046c2290052000c1ce8f2b15a22b3c61a85f51a1901be27f83dc8053000c14d808d0b2a00a42a3809505da171c0648cb50d2602ac65a865f00dd0326001839d0b8e17f447940ab800232d434984d50cbe02eca8780aa81772a9c9d18aa4812b000c1ce829b0b2a151c014808d00023cac1148c2b0b96250425f852d0b0e17f461b4003812a092c001800101ea17fc05d823d011a3cac1148c310fa2117c61540bb812a092c795811a812b000c07a808d000202540bd80550bea020c390800f008e02ec64d8cbb1966134420a84050cbe0d2c546950f14ad02ee04a817b00aa03d42fa8721030e020c0078003011a00041a580bb196a0bb4271865f14d2543c55240bb812a05ec02a87210106011c046800301ea17d40c38415010a171405d8c9d0a6a10140648a52817702540bd86d3011a000c02a80f50bea1b9c041800f0cbe0d2c06780c3131d025603f8721010602140078033008e0e6404a80f50bea000c04686e7053613d40c380cd069602ec5778cb505da3e6432f8363269a2b1205dc6f701761104626409589ea03d42fa8003011a326c65d8cb3069610540ff400381ea023400094090be601541e783cb0006065c1c78441012a1c845ac8324812b50240008055000613dc1238249022e0a5404a80250d7204d42dc8fb881eb0004795810909a6015400180f505aa14ea08bc00100aa000c29b852f220903d604680f5102620441259075067a249207ac1090086000402a8003011a0f3c1e58569078a1b4c2e480f5064a1c8498a86e7047a0e3c41f94cd029903d608480430796172404683cf0da60f142b4800100aa000c297837701ea0fd41c784410f26201428d40f586ee042402183cb0b9202341e786d3078a15a40008055000612f42028511086a11041c78129029201fc0a380f527422a72084c08d28120a6c0848cb508be037464b8cb30a8e176432f8535157a201c7948f190cf228645028ab5036a31b2084c3dd05365024046845f12820374325854702123ca4796826a8213042464e81d919350426126886d197503761ee845f04a6036c14d940904963edc6a48085001e0b3a05dccbb17c23272047c14b03f6023c02a40af80d60b7a046c14b03f60154046808f88be013a046c14b03f601540468813011d02360a581fb00aa3cac817808c811f0a6c2fa824b010a1bc4030c92307b9013e00080231e56013c03080dd00c20a6c04782e90d2600047958547045230d42e585350cbe02ae29f8abf0c6a2af2047c0611e560f74276808d845230da030c29b000201847f28cb880c3000465b8c990a8e5032027c001004617f40c3804f2a1e018464c8e9b196d01862fe82e91e56018408d8f2b045230dc29a865f0d2601be53493a314d5018679580dc809f0004795804f01ba3262027c14b03f617f4196808d0002008c1748f2b06ee01846198c35186e15ac02740618002008c174814b03f617f4196808d020a061c7958229196e10e429a813b135d013e1e1826e8047502473f84e70bea054a009c24b010a204c2fa814b1fde0cf40d585be80030004030801302f601542fd829b282a004c0bd805500de))))) (q (q (q (ReplayFast.packedGroup 6 0x3760b2840509fe37b425f882480b7045c0b0816502fe25040ec86ed012200ec00080dd00b6047c6f688751bed047e08b816102ca05fc01d800103b21bb44a080dd00b602440a48085047a1f440518ed880b7006414d8547022e0334014809103b22f947578eb91bb60aac11d927b06c61f7400a800f002e02ac093925d00b6047c1ea8f23134d03760b28163026613fc757848f023203720bfc03b00023b6c0518eba822f00640b0802901220a6c01d8001212e2f048a595a902fe05940ee81171a7e37e40998eba83bb012c14683a283a7348467284050a6a07dc1ea9466822f05844a081652296159c84b85c50076000408b8ddb080a14d43b486ad03ee1234adb411782c2059484b803b0002031c265811682ff006414d914b2b522f0484b81d902c21bb4048803b08be074c0bf41b78da610140db955083a7117c84b81dd03a5078e0678958838b346c3048535038a33c20eec65f000213242718df11baa033c40c8535018a36ac33c898483a7000484b80c5022d04de01c8136838b19e453483d5154905fe01d800125d2071400e817e838b34d469d85871a3905fe32f92e9053656a401d800102fe3b746fa80c702661c1c0e28eb682ff197c974829b2b5200ec000817f1bde031c07a87071d6207167919349278d05fe974853c822f033c383411380720f04202876f12da1bec4b940f98da655444bd80c71bad00a602381570101006612980db0032020400a800f07ba00a407c86cd08f60e2a07cc029003202041ee8017001e005414d88090a8e07640b086ed012213fc1c593cd00ee0edc22a8515258e03e40798127032205fc32385d681f3006404083dd0052003c0ec816109fe0e2c048801500ee11549638047007603ac5b6835d24ba4cc418c407781f601acac0402981220064040801500523c641ee880903b20584376803b00020f6c1dc914b08aa0df427f807701e6049c0c886c9022e07ec8bf91530bb501de0b0801901020f7404880150052452c27f83b903b22db41ae925d002e003c02d93fc80530edc28593f101f500660b0809103b2055c0a48019005201dc8a583dd022611f480e803b019e142c78c829b2b521bb400085790c2a558c07c81a3841a05460a889871266154c4c1415182a224c42a7893482a315442ad89848227452c048815103c6407203bc14900ed03e6371889a80ef058403740298076052400c815702c20a6ca0a807d00de0a6c0ec81610dda02448a58bc107ba56a40d080290cca01dc097835902a215e4311841107461bfc01d800102ca08340a9881b0266550a03bd14b0052199412d80d104660a242eb82bf13fd00660a4816107ba13fc23d8019002a488c068829b02c205240ab83dd09fe11ec00c8015244601ac03e914b03b202442bc861705560d64133401982c205241ee84ff22960f6c1bf8091003251e499d801a8033055c0ec8091053605840a483dd09fe452c0d0844b08f60f6c1bf837d08f2117c2a393cd01f200640d1829700ee0a6c089811729d229dc177918e822700ec00087dd0226083408e41a3a79a0d64980831506de27fa048c1d90bf63c249b681610346055c0a4809103ea13fc3c2837d27e902460d1814902c23c242fd809109fe05c40fc913f0bf607640b081a302920244373829b1e1213fc8a595a9038a074c01d80cf02ae000422f8ddb1b8637546ec8da503ba09ec2e686d305fa28820eec1dd1b4907e689f85fb02c2068c0a480910dce0a6c78484ff229656a40e281d304a6036c1c68bbf1a0e130419341dd818a1e920e9c20b1705071678481610346052404884ff178217ec89f803b08be05c4000870b2086268a069c5490aaa2612048d409034605240ec936d0bf644fc14d825301b6117c2a380d306fa0244795814123220edc0ba4091a812068c0ab81610bf644fc0ec829b003202445c988710802035c1aa82ab0cc60f1c35140d38346058422f8bbf227e0a6c2a38f2b04a6036ca0481490bf600ec888868d038a004400a80e301de0e2c041896f2206130432a865301a6265a0e2c1a302c2076422f8bbf1e56094c06d9409029217ec0e28141247246420e2c68d1e56074c26041a382c2076478485fb227e00ec00082531012020400a800f00f2071406880f301f6036c0d18b0d1401068e22a844b076e446c27f819103460e2c8ca8f63022e07ea0e2c081008e076478485fb053607d40e281f903ba4c047a881ff09fd07e62fd8847005a4fd20eec1d90bf6020402381f51e1207742c78573033213fa0eec1d90bf6020402381f51e1200ec00a829b040209ac94381dc838b07642fd8081008e07d400a913f05362024042803b00020a5c0fc86c103f60714103826b04030c1418741c58ca618543738017001e07fc37f8201061a0712105c9d116ee2b045bf41ff833247820fdc16517ca307c3038c0883f30a5c2fd8081002a0a6c01d94632aee32f410341f5a27e00ec13087b52afe1adc1af86552ac5077692e84fe83b309240ac808483a72d9c0a0865325b506d6294820483670f540d99349082e235a0d9c419083a23420d7cf2b02dd06ae20b892a83430a6c7a885790c2e189484d4197815e0c4a0b7c14b0342065c062816e83431e7c0674197829602cc0e9417b83de335204dc0b3013605be3cf8000813703140a58051019e05bc038813b28e605ec04d821b1b71) (q (ReplayFast.packedGroup 6 0x17642e68530805b00a400a83af005a0efa01bc25d0e4100b601b843c8053094c00a80db0052002c2f9824b1a920344022816109fa00ec7db8813102241d406a8bbf02b2037405c4029802a0324014844b008a058412980db0076000406780eb01e617e40b880ef012211ec234802d169e037c01285ef0fb103ce5e08015007603ac0618045019205840008219009e04cc08880f901e64bac40483f10286278c81e40f986ae0102079cf2b0a760862077c029002a3cac2fc93f502e2009e013802481d70054064804504a6036c0708f2b099e03ac2d093f50a7503ae22584690b41032622583b90aea011400a825301b617cc1258d490f7203440b080eb01de032429d40ef8096203c4d084b30a7503ae00a803b008a094c06d85f3049635243dc80d1068a02d427080eb0096203c4d084b3046903ae05a84e1068e039e111824481c700ec00080c70432033c04a404f87521132014c44b008a058400a804f005200ec06780e300960a6c1dc95a90746077488091fe81c700ec00080e101be031c2658858809f094c06d824b0be6013a06ecf91058e1192022c01502920da4408800b0252011206ac0492a69034614a82a102ae282205cd04714110296111828281230aa449e8d97093d01f6154893d093d01be76e94391d6100660ad808504960cb200ac0190bfa0054125825301b6013e6a4802905360d541334015803217f41ee84f908be50240b080910076000400a804f00de029403e80b91bae37d43c68dac817302e41118da4817302e41118dab039a36ba05cc2231b5101f604880192812117c2fe801501fa3cc414d83dd09f2013c03780a50076058403e80b90a8e0344111867e81a317f419b40b98076037408c82391c3501f603e8d1d02323aaa052c0290536094c06d81d905560064a0485fd07ba13e407e8f31260225ba03ec001098a04cc0aa404f853600a400c94090bfa0f7427c801501fa3cc4027803308be151c25e81611282024401d8001052e185430b80d50af20ee421a807d018e02945ee80bd1819029605c8b41014a093459840b9803a04645eb8125180901f65bd8b7f17c22daa00ac03b0002031414d8029003217f412980db07ba117c2a380e3009e0764068835f04ce01f400a8653058e05ca00ac161009e005400c85fd01a20d7c133807d01d60f7427c803b00520a6c22f854701c63e4407380b881d70f1c884868701f5039e00c804f002a117c2fe816112825024453830901f6114c986844e817300642fe83dd09f200ec014829b08be151c05c80e281a300642fe83dd09f200ec014829b0122094c06d845f0a8e3cac0718f91009e0344075808504ce0cfc1aa87310c2a185c2bc83b901ce0d94488854f122903ae00c85fd07ba13e400a940900fa050407940e3807609ac3988ab702a103761b38154817b101409b896d0a9e25aa027c04f017a3cac041808108be0a6c2a380190bfa0f7427c825301b650240b080290122076416982970ca62d6c5b381a104b20ee40738996817b013c22f829b0a8e00642fe83dd09f2502401d80dd019e059c05e40dd81023cc401780e701c6006c8da83b8817b25bc0a089110e1614d44d1404f8102050c22f829b0a8e00642fe83dd09f212f4014809103b200ec000880b009e03f407380cf02ce0ee40d0930104b601dc0f281f3103502ee3048d3680ef02ec03b89310aae25f2027c0190bfa013ca9c40bb930624cc2a6897e80ef15242a8892e809f00641af880b0102117c14d85470bfa0f7427c816112825024014809103b200ec7c880770622013c1dc81a12602505c00086a70e4e1acc2bc86230a16100440d80c7011a19cc0aa811b0afa2172046c90d1216106448a4077810200a404881d9053600ec15c81a1040e0ee401881b901de006a037c03b02cd00f6265803c8033058400c824b010a052402dc5f5011a01ba00cc117003207640b086ed0122016c22f80770c16185436180dd0176250401d8001023e02f205dc4ff0536151c05d80eb17f903760a4808504ba194c1d5407780520a6c00c80cd03b20aac0b0845f1282016c08b86ed012200ec00080dd023e02f4a6d836300ee497436480d107564e5433c82eb231d01de0ec803b000202440b086ed0032045c02d845f1282037408f80bd029249ec00a84c906c603e403b845507aa003c15d818f01e62db4a3292c7070903e60a480ab033a1b24791830a817b132427f80f90da602f432f8f7e81f337d46ec8a031bd502f605e84c90da6553c0db80f9107a106c3018dd2823f132401d800102c6031c27f865f026e3dfc3698ead0f423ada06ec29b08be151c02d811702c2024401d800101ba13fc05d80c709c6047c075c4e300760004063829b0a8e197c07581270a6a1cfc76e41278cbe138c3d08eb0823f3aa4769865f0a6a03aea3f897481bb058408b809129b6037476882291a59037600c814924f600541b1816100b6045c0ec86ed012203741ea8077023e065492e80eb0d9200343808a2b05ca288a08fc1d9029249ec00a801900ee11541ea800f022e0aec0c780f316da51947b6838681bb0524055819d0d923c8c32840bb89fe379c6ea8def1be21a4c26a865f0a6a02ea02dc45f02c2059408b801901220a6c2a3894102fe016c06e81631e56074a06ec94101ba3484a6d8dda81bb059406e94db029234f4042823d0fa1) (ReplayFast.packedGroup 6 0x15a401e81430186021411e80d0807b006400a8f2b009e122c023805d0192502401d800101aa3314664803d0e2d0356795804f0916011c05c85690076000422086ad01a902e667184cb0171035600c804f0916011c02e8f2b0076000469094090fde3462068c01500760004a928cc48187051466e898d19b1011e14d801504963edc0428047126d0176378848b009e3cac00c801507ba250425e80b9078a1724369805d080a33640fe8cc48173005401d8001199e338c2838d1e809f034400c85f5018602e42fe804f0dce3cac00a803b000203546678ce323a2347a06ac0010da6048466c84c90cbe031c7bf83d503c5034606180b9003217d42fe8f2b002a03266688d3f19ca286c69040c388be006205cc04f003217f40668f2b0536005401d80011662337c0b280b9009620243908b7900d20ce4542865f2832031c271818d25bd02e6795804f003217d469b85690bfa059466f85c50af6005401d8001030e02ec68d8cf10a6a507c11e8679010a12d432f80c71309013e00c804f09ce17f499285f50af609b2052cf2b02de0062027cf2b003205bc00c85f50bfa3cac00a803b000215ac05280b9009e030c6688d3f08823042061c3c106ee3cac00a803b000204846678ce304de34c205cc5f5019a0a6c00a804b10121c845bc89cb00d2506428c8ee6814b00642fa8015007600046658d371a5a10ec608845f1a35013e6628cd91a32347c0a281050ad20f147dd87d31fe6348200ccf2b014a0064795804f004a089c270404f8032013c795821304a6036c05c91f701860c843908e7b283a2a1c9e3837d0bfe4acc00540c380323cac27080b9002a13340a583e1088200ec0008c1109d502e600c8f2b0432030c40980b8818700640278f2b09c208642b585f3098e133c00a84cd007600041fd810518321f6c3eb87fb0ece160428b943d04f23ffa05cc03b00323cac10c821315e1013e795804e812b090c49e8322809f00ec000801f014a013c04a819b0496133c190801909c20054266821304a6036c01d8001219a41dc1f0874d0ea21f547ee83ad068e0fec082843b09ae41e43279487067e131c1f882631d2e075c7c940a58032037a04ac04f064200ec000814b07c22f343d483c1002a133422083770032473c2704069852a461a027c01909c20054266821304a6036c40988090e420a6c27582191f32052c1b183e10882002c0278069098e0bec163920880d315a402586d30b920bfa027c14b07c215a402584bd09ee131c36985c91001006605a800b1e56013c1908015099a00640a583e1088202d401d800100d2131c1b49359078e1b84014406987c202d443d84ea809f00541298f2b099a00640a583e1088202d427580db009639eca2b83630ada00a49ac84c70da60bfc1298f2b0032036c73d8363016a052c025945700524d6426385cd09d500a6377868520c100661298f2b016a036c0cd8019098e00a4173844508d24bfa014cf2b07c2133c00a84cd01fe040a00cc0b51e56133c00a84cd09d600641e683e0803300640af80b50de23cac0cd800b07261ba492a8571002a02bc26784e3007600040638445009616a40148037069e09a4403830b294a0e8c1ba95a91dda200c8b5893503da0912014cf2b016a13ac2e686f10b52133c271803b0002031c00592550032066c01495a9052645ac016c66d130d00a679585a9016a002c025803b00020e8c26d84a9048a07b43db4019816a3cac404819a802b006484b801500320524408800a80333cac0148253002a036c01d8019005a013c04a80b9068e084c257804f002a01a401280a5047610ba052c015009e00ec01680950062029468540b99e56005406a8218814b00ec0168015009e02549b0802906fa058428180cf01864c7a04ac015012a029421740959e56005406f801500760372027c02d1e56005403480b50a76066a016c01908963cac00a806904a6036c01684692222009a016c04b005a092ca428253002a036ca2d80d100321ee42258069005200ec28180cf20362cf49d192c2805b3cac0148015007600042ff802d008a058428180cf009e13244bb4019802a0b9c03480290d9200540128019012a10f41fb869722f500660148015097a00642724095802a00a42828015005201a40128695237901a603480951f6e04ac7f34095802a025405c816107c102e604a80150172133c064832100764b3c00040df81ce1382064c81300d300540349289001502e604a8029002a00ec000814b29b6052498a83e1098e0c84408882d09d5025605c85bd0172025406480df002a02d412980db0076125421783470149037e04a80b9002a00ec05a80dd8002457c11484848193025405c8015016a00ec00080290192457c3fc848481930ebc1d08527085d025605c824b002a02d4014803b0002012c40794850286032406e80150052140401d80cf012a168206ec4e5003a03f4039875d1fba3c4c06e83f726f210ba06ec4e51df20ebc1e98ff30741032605c812f0896092c025948528b60054014825301b6140c3dc8482812b00a400a8095045210f204ac0c309c6025205cc07100d300a400a80b9025e0584064814901ba17fc016804f008a140c264806901c6137a06ec0150192052405c816100522e6a06ac01501c201c401d800122be03e2064c0b9025e425205cc0150015024611082c2808b))) (q (ReplayFast.packedGroup 6 0xee4234857300de0f249e3806902721b0424085031ae60d7c1c0831300363d3c1498dc080d30164009913f0016094c06d800700121d7c23483b9090e461491a4009800e0164025805b002a0e8c96f806f077201a41bf800880df004c89f80152b524a74142406980b2012c1d1803b000e033ca2d8013227e002c12980db076e1124223911f03be140c50886dc800f004c89f800b00b2516c025805b04a6036c00a8e7b28ae01843908809052a0d8c01480af00824d6403483a306ea4a74935801b0772183c1bf866505620a24003847103061b72034c013227e002c12980db00b239ec14a945b00324404158853a80b30164037844100b6004c89f800b0032005401d800100d2090c04a8323179a21ec3d482b5009a1dc42fc901505aa0bc2037c01500b601a41cd4061a5be4f1c3908809095a02c202cc05900b7004c89f800b04a6036c01d90f9222219d429490a900960694234405981220062023c22500310116062808c8083012c3ce8c0e807b0f54539402396f2003c1c283d528e9004e00c82290026117c0098019002a0e7c0118531007a052c226880908820f140a18041087a132436984a10fc21dc489140418046004c01e8809028600541cf814b089a1104005801900760004026808b22461dcc3b386ab07e24acc29d403d802a0e7c01d8001003200742178101011600f41f89137207500f6011800b085e00f422692550082111400c8071002a13a4151404180760004067842f018e008c21e85ff008a197c4c386791e52027c248403d802a024c1cf40239026004e01d80010032094c023801301b6144c242844d029610bc020918d07ee0d1c39e4013804600f400940238536011c01d80010046052c7588edd0382151c03781650f5e14d42e6865f0e8a158c0f68e370cf223d2011c0610076000400c801d00b61d5c3ad8efd0e9e0284080802300b2415c0a1812c80b7018401d80010032007403c93830141008e023803b0002016c011806e814300ec0008df52872375a03cc29b008e005401d800104a61ebc3d887450eaa01e406d8df51bae37bc5bd91d905ae0aac5de85471bee14d42e6865f211a158c28b863b283a19e416c8acd145101e6023803b0002006400e801520ee1f240118eb0808f0184220848b003200ec0008079002612145e687a90ee2449440840138026011a03cc0190076000403c85311d6e2f3420281330f5a37d43e781c10f823b8a03cc0610032005401d800100f212145e687a90eca013404580c50d561e341f880ed092101e62458061003200ec00080790142375c05381c117b63ae426486d30a3a496c755810d118d028603080939ef6006203cc03b00022f343d4806108823912030c019002a00ec000839f1afa0a6c03089411b2a04cc38b80a7002607043768d9b0a8e36740db8ac080c300541cf8d7d0076000400c801d0296018438b80f51b3501a6110801880b71cdc76b40478bea011a016c2210505006600c8d5b00b50066034801900b6092c04281431f6e00cc89f8013102617d46a4802d053600546668b351a3a33848d080931a6901a600c805b1f6e003c1258085002617d400a80691cfe01e40b7405b9e5600b400c805b0142502469e865f0146052c273810f26a23382051c02d00b6006405094091a7a34ec2e68015199a00ec69a84ab08821b4c264804b17290286016805b1a5e00b402d803b000200546668d3b0032117c1b68d1c80b7006402d955302dd01761a68999115626d202dc0191e1217ec14d80150076000402d84f5009e05c402e8d371a3633c48a78cde80bb005400c829b0bf63c2402d84f5009e502425e80c90172161c00c8f0900b613d400a829b0bf6013c05c94090076000466c80c700b9013e02588090e42272c02780b71dcd017637380c90da61734083928080b700ec000805d00b634dc68f80a31a6101762e7801880b700642fd803b0002016c68d805d161a1b9c69086d3021217349408ceb1e521cca02ec05b1a3200546628d1b007600040728cd880b7006478484bd002a00ec000805b1a5a3324220887b21e634cc0a281c119b9016e00a803b00020db43038cca809f441cad481470a3100b601680190076052c009829b08be151c79581c1014e1bb402d825301b6013c8828363014213d400a800100ba332c68d8d371caa34b202ec019005a070402d865f0ad600ec0a580130536117c2a38f2b014e1bb412980db009e44141b180a109ea000402e8d1f131a34c202ec019005a070402d85d90076052c009829b08be151c79580a70dda094c06d804f220a0d8c05084f5097a00042b483c50da6048402e8d190d261c6441191f310864e8c42040a187ba117c2bd80010cbe028468d8d370176071429a82dd19e21c1433c8a428143250426488ef0da6347c2028a3301421be49d188ec80b700640168f2b00260a6c22f85470296250469f8d21273634e2027c499168100f64098060805b00f401680a4807b00b401e804f1e56006400a803b000234b4665843b277e346c0238c111a6d00b6795803d0032013c73f8cdf00760004063940902ca2cc4597857b0536005432f805b1a6e171c01680bb1a36151c67885350cf22af2016c8090e4201a419c802c807b013c00c93bf0079017600a803b0002331416e8cce807b0064027848b008e017479580150076000406494090172) (q (ReplayFast.packedGroup 6 0x6ac494403b800a00447fd4037a82e065a019c005039645e40d38618802300140088031001200b64db90050c31006600282a48023001480e83d9074a40945be8f3b1eea00343fa9025000203140084013800a00340048618801b01240ea8082801300148128009001a004c93183dd20ea033400c820516fa076c3fa82fd0412407479382bf0292067c3d180d720e60ee42d6926501050066006801307ba03347958019006240740198e11005a073c87d9005056e44ec93d94f7033e19dc09f4033800a006480e83f100263fbc006867908be00248128001004604c45d08bb100721f9c8a4402d803200c40098fef001a19e480e83dd019a1a0c93180091c2209fc1ad81cb22f202aca7781a90102020c05781830cee16b418a87c30ba5008e0f784288033001400686831ff5005e00288bc802b0cf423180848027001400686831f0e3cac00986790f31004e8128001001a117c06280cf00122504008c85f10b2107442b400d9e5600140068009204a004427a819124c63fbc0c2907517b602040078017070e0e2c1ea93cd002621c44e48a47026207240f34011801a004423d8471203a3c2c00a4011800a002427f85f1204a033c0008019040a418c80e83a51e7635c47b7801080331a2c00c9395038e005200cc00909fe17c434580191ae2008c1c383a520ea097a011c37f13bd0066002901d0f310036002800d203a1a2c3cc400d801a13e481280cf003215bc2ba85f10002008c1d290750a8a00b479d8010805b13e406785f1008e0002011c00520c61e6200cc3b9001a17c427984f9204a4efc83a83e50002033c6b884010a8a18e4008c0c50022260c4c3854b12fd00460698134801b002400683d5070e0e0c00780830b5a0ee423680d709fe49ec839400d800a0024006901d265208dc3cc400d801a1854310861d0cee035a006c0130012409400c84ff000a4f34008894d04e209cc147829906e62f6c0064011800a076c008401980262724004902509ea0f6c93193bf1ae221c41bf8bdb109a066400a926320ea001405781c9002e02040c5831701950056002879880273c2c2b7846d02e9002600484e7035d004632b89fe801b4b1c18a85d68013002480e92ef02de001402f8798801306bc13a8f64800f0a74002c007002a004c00880a7015e002422c8019009a3c2425e85fb0076000400e8071018a0fe4002813f030a064404093fd0066079402b84fb0e9a09e436c400580120fe401d8001018a001c00880a704a6036c22c8019002a0134009829b0bf63c2400e80230d560014006874f00ae0794135836303264414438890a801b00ec00080c500120fe400c8015009a008c04e8279000e004c00881c102963c2425e87d721ae11ac0b2868f0d2e5194006402380120fe401d8001018a00440a58013000e44fc0e086e7003200540268f09097a17ec3b387650fae1f2c86b846b086626e40b240118012116400380131e1212f400c8071002a00ec000813b008a1c5c10783f90ece1f5c90f4009800e004c78480090bf600ecaa984f5002205c44a0829b227e151c06794090dce0064038801500020314016847b08fa04e4011944d015e505478c896712e201a40d182592b3500b601d8001018a001c00980092aa63c2427a801112820a6c89f8547019e50243738019002a013425e85fb008a244448989170b3637c46ec81131bf1002600980071e1212f414d85fb227e006403880150076000401685470012033c09d8037128201146e98de7018a02f2022c019002a013401d80010182047201bc00701360062004c0450116001c0098f09006e0d7400a80a7015e17ec9fe803b053600b4004820705720c440c280810066070479482c503ca052c89f86e71282151c00c804d0002007406280570e9a1d2c3a887651dfa1f3c35583f112ce1dd402781651d5256b4769404f80760004062802d179a126c5598eae808b001c00981c1029600b489f8015007600041b58d8c806f052c0098007227e07043738015005a250414d85470076006402685fb00e2000409f8037008a01747918f291e32011e0628076808b001c00481c10fba087c71a4037802a0064038813f000e004c0e0804d1e1200ec00086810d8e4e8c7b1838b001e02040c480448013001c00981c10296094c06d85fb222232f400493ba805b117c0034011800e0a6c00985fb1e1244fc00a804e8013001c0098f090bf605c4294911128ea0a6c6b9930109fe21c4882400780b6001c0a58019002200240164011800e052c02d8013227e002c00c80710aca24f401d80cf00fa094c06d85a725fe49541c283830022018c2c18f190c82293c2e68168801300ec0008019002644fc062800b000e0e4c00a80590792052c03e825301b6169c2228047004a1b0424084bd00e203fc00e83ad00a60e04a26803710120c4c0a182791df21df43bf87650e9e002404c4053802644fc0058047004a00ec1d680010032031402c8007029601f412980db0b4e11143608481097a01c400a80ff019e4bfc02d92550ae200741c5834b00c6160c2048641074625c404495a9253a3bb414f808704c60c7c0a1833f12ce07cc02981b1056a01a637a82c080b3004c89f800b000e052c03e825301b6169c01d800f0096342a004c0052115001e02d8013227e002c12980db003201c400a80590096001c0048f8d0ebe) (ReplayFast.packedGroup 6 0x16e0028b0e80b300142034057800a33fa029c0050779013e00283ba809b00141284047800a3542022c00506f100ee0028370806f00141804031800a080a017c005041100b60028204804700146734019800a0af200bc0051c0d004e0028d048023001467d400d800a08ba003cf2b000a001c0a5800d07b213e400a80171f06002483a894124c6004478c8ffd0f3e0004009802d0046116c00c852b0cb62322016c005040a06fc3fa82090a560afc32d80cb006e023c92e808500d64e72011c14b13ca27a44ee84190842276c493815d0312279c4e086f30936059200bc0050022001c00683d909f218041ed4011800a001c0a5800d07b213e400a800907b63c643cf8001002615ec29481b508be19f42c48011128200044f289e913ce2774379842102a50036002800702961e7c0008013001200340118d03005a147c1598f0a80230014000845b0a5207bc681400d800a00243cf80010026003422d852b0af6001c0a580111e32005400c85d9002e13d41ea865b117d005e008800700123c641d2814b12820df402b83dc8023001c27c83dd0b8a00141d28009000e3fbc9a384f90f3e0004009800d002e052c4a0837d0a2e008c9508d0500760042011c79f000207bc0064019800a1432006c005000e052c1d2894100120df43cf80010026013c029800d1f161fd4950843e800f001400480070a521e7c00080131e5601ec67040079e56001a007c045009a00644f64007800a1e7c1028001000e0024007837d074a004c6698cd9004600bc1ea85f70bda339478c8ce30cbe27c44fe878c805f0014011879f0002003c1d2801319b200e466a8205000e00241ee84bd005e4d1c67185d1183500be28f8cd916062c1c2b78a7f1e16213466f843500cd008e002879f0002004c0f38cd4801f00143cf8001002600241ed8047001e00bc018808319aa008c1028a87278e33644f0853519c617b410e8ce0808f00143cf80010026002402c81b51e56011c670405980b2012c00480491eae0e1432183d907b6016c02c804b001201247ab83850c860f641ed879f0002004c00388c3077211b47958cd919ba278429a8ce30bda17c402e8ce119ca1a4c4f3405980120e1432183d907b6020c0408a870286016446183b9086a129c795879f00024f1c1ec84bd002633648798cde80b30f6c1c280590012020c543864307b2016e3cf8001002614a4795805d160e016a02ec72b08f2196a02dc0090a524f1c066879f0002004c66c802319c2279c4f0853519c619742f8878b19b90166002808116f2002432180cd0f3e000400981db001a08140df8b7d041206ec2918f2b057e0f9c5c4862900ca0c64035828119ad015e0d988db119e108c4704053800a052c22f89410012014c445800d0c6e1fd43f4885280a700140a5845f128200241be804f001a18dc3fa8209057e1b74218845d07aa095c46f404f911e223420b841b08322244424889909f23c8a009c21b002500ce018945b074a4b7c451817c8027004c019800508be002483a8f57029625047f780151e321a7c0988229000a3ba40a581bd1cd239445db8bb309922f3420283c10072384432f87ad153e2a341c882ad152a1f3c36a86d109ea02fc299853903c21d041f98e6280670014009845f1b6a00e41148dbd0d0617b425e8032808f001403d4033800a36d45b281bd00123c2c2b78a7f086a16ec0338dba8027001400e80510012145c0198dbf08be004c6da8535007250e43d787b10e8a1d54023856100ae157c21385c50b8e0f6c6de837d036a27ba023c00500e2001c294807b1b7900f632f85c2806701c4114802d800a00b40a580090a2e117c0098941006613e458683d907ba3944734837d0b8a2f34202803b8a6a1ebc5448a790e8a108c8464033800a052c22f8013005a01440048f19026200cc7278e690cbe1734ad6852900b2016a019c0050296005409886d30992197c940803d03a100b6002814b00a200247378e6b0a5206d422f8b0d1c0e394c4a08f190fee04c2011c00502f5006620d89f280232f34a1c8d3680130014008801920c60f54004845f002600c480e8023204a27fc00687f513fe407402786670bc21524a344023a72a3cec0194019800a004401684f900464094102800908be004c00c8000805b00140119025040a002422f8013000227fc79180468047001481282050012117c009801107aa0e0c01193cd14c1008e00283d5040a004c3978a608033033c0234013a9e6151c024808280230014004902500020f641d280130ca6076c0088019004600145d08bb9170e20645db4019800a00441ec90250026076c00483dd074a061c2e2800100a62e845dc92b70cb2016c29a89f9083a27d2009c00500120f7401d902507b20e942fb802d00a600643898187000207bc00981c280a700142fb8187000208140f781c3272a4f347918096805b014c004803100ba0014016405d800a002400c90250027297c006801305fa4992029c3dd007617dc79583d9074a0024812805900a5016e319943880b30014098800108b607b41438e0701ee001c0a586e7128206dc5e44053800a0f648128205074a0004029894102962312029c00507b2409410283dd007617dc00483a5030e014c9e681c280a70014102838b001e1864149866d1e3d013e7ba91d927710116022892c809b109420f89ea808b)))) (q (q (ReplayFast.packedGroup 5 0x154267402f85260a44026402d80a200ba015c051005900061d38000805300ac0004023807e0002010c68f00d100760068f00803701d400140198436000a00bc14b0a1d004e378808c801b07bc001c0070006004c0054003800e005c0358003009e3ccc003800d00b2036c04c8221004a267c00c4017800e000c0278f3304520032009c0070006013c00980631e660022009c0070006013c049814b00a6004c022810b118d004e0038003009e536c006814b2596014a001c00700aa007c060801300c6045400b83f9027a0114001805324fe16c43eb4017800e002c009c00700aa01440b180cf000e3cac0068013016a08a40354013800e019402a80511e56003408880c1108a004c0299043006e012c4048b79028600a443184cb0da621640f9809508f6444404440139e56001c02a800d002e0194059804500ba017c7ce87571de6006c01b88090286004a00dc0072086015200bc007016a3cac04b40138202031c00e80730eba3f740bc84e302ee1d6c3b3808b28223ffc18d8035055e03c4890401186ea006a004c0b5012d001e7958017008e001c22f879f0121001e3cf8001002e011c22f8f2b0022008400994390f5e1d1402d80db000e002428b80c7007a1e3403d802309da14a401940219e56002402380db002e016c53f800702c61e7c00080c700da0e04817802109ce033c04e40218012005c02380070f3e0004063807708be004401c807b0042008c29584e30cbe3c6402b853f010205b2036c0070f3e000402380c70012058c7f0807b1e32197c0678956808f001c3cf8163019e1e7c0008007018e0024023863708be214c42f81d706fa216c42a854f08461c32023c79f0002001c06381ef109100ce166814d2161005e003879f0002457c3cf8001002e00cc05181ef001214a4114806e802f011c051879f000207bc06d800903da01e403e81e9000e1e7c00080c10012149428f80db02c6400c06791031e16120400b84bd09e61c342e6807a808f028c3cf800103de036c00380091c123e743ab8ef303da457c05083a5278e4b7c28483b1236201f474280870d12011c0368e1280fb028c3cf800100fa4b2c0d780868147001c3cf800126d6028a019c03303e1028e7ce8006800b001417b40a1800a0a1a04fc00505f1027600284ee813700140c04099800a06b204bc00504a9025600280a8812700143df4091800a16d2047c005119502360028496811300141324087800a2f22042c00520250206002846080fb0014738407b800a04c203cc005256d01de0028d0280df0014728406b800a10b2033c00502450196002842a80c70014207405f800a103202ec0050815) (q (ReplayFast.packedGroup 4 0x29d4009861b03d1009e89c8005004200ac01180291f5a05ac1c24021852e0a9c0188af8800300f40178043004a02d424580050a520df4292851f22a6000427b8013004e195c24f95ad0551000600184df050600fc13d85d100564fac0008a190a6a28f2009c0b5000613dc01380130686012413d8a17142a287450f80470326109c010404980260904801865f14fa2912023ca150662288201fc03f0005010e01280b500064e5401e85290c6e3c6427b803f89be0a0c2e881eb128900f60028592805f0f740174005800a1ad401e80031e56009401f803b0296010c2a0804584620f8201fc03d1e561ad401293a3007e010eaad84c6807f000c1a180130cbe291201ec00507b9009e03d8f2b0462131a002c03d08de3c2c23e86bb0d6a00bc92d83b9220600ec01386530cd20a4c14882db16a2001201ec4e7005f3cac04c8024804f1ad434586e7004e11f40224027804e011c35a868b0d76010c01e8083005e012201ec6e7007e00f2024d3fb005b075401640478092008c9329005057200b2021d25b004a011c2219423057200bc8028082804f009c02140479e8644ac03f40279e66496c01340438d6a1a2c3738043008b02b404740438d6a00fe0038502807b02b41ee8042807312b45dd403780aa058c23b904a806b3cac00380968067) (ReplayFast.packedGroup 3 0x1600f80010bda001c275801d0641000600380011e56006454c80d9000500062bd8459000a00040b180070006009402a834100260054378801b018e11dc430885d00421cc4392885f10c618b4337869d102e20742ad859d1092212c15f802c8043058c02a8477018e000c795802510b2132c022401b8002001c0018025068200da00ac00102c6001c0018025068200ec01b40139e5602d407480ff027247a401d886880030014000803d0026496c73f85e7002a00ec37e8164802700040018f2b004a004c0a5804480273cac00d4001800e001400091390b26147c2929153004a02d4017848b0042009c01f84f71e32))) (q (ReplayFast.packedGroup 2 0x3e19084eb0066005c2028535004600a43bd88dc801b0014019800100ce13dc0a585ed013e202401c931923fd00160068005009600042f6800700ce1c845bc80c5001e11dc0428848801f1c84030880928b6012c0a584f7029e010400882111e6e444401c81830056003a008c0010bda033404d837f0021) (q (ReplayFast.packedGroup 1 0xb9c795800309c1001600280710011000e10e8002800b002c000c0351e5600640038005000217b403380330d6a052c27b93f7001a003c9dc8a6723fd) (ReplayFast.packedGroup 0 0x380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37264 : (runProg 6 (evenMask 217) (s37264,get4 s37264 0) p37264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h52 h71 h72 h74 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3822,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1036,Z5404,Z1036,Z1036⟩,⟨(R (R Z2166 u74 74) u108 108),Z6664,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2907 u116 116),Z7506,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R Z4781 u8 8) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1351,Z5804,Z1351,Z1351⟩,⟨(R Z2376 u102 102),Z6827,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3137 121),Z7706,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z673,(R (R Z4903 u8 8) u72 72),Z673,Z673⟩,⟨Z1527,Z6041,Z1527,Z1527⟩,⟨Z2485,Z6977,Z2485,Z2485⟩,Z3272⟩,⟨⟨(R Z803 u8 8),Z5044,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u98 Z1754 98),Z6346,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2774 u38 38),Z7369,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z5649,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u44 Z2233 44),Z6715,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2941 121),Z7537,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4827 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1388 91),Z5838,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z6858,Z2406,Z2406⟩,⟨Z3181,Z7771,Z3181,Z3181⟩⟩,⟨⟨(R u10 Z690 10),Z4934,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1564 27),Z6071,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2574,Z7008,Z2574,Z2574⟩,Z3292⟩,⟨⟨Z830,Z5136,Z830,Z830⟩,⟨(R Z1815 u97 97),Z6460,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2824,Z7399,Z2824,Z2824⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4727,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1161 21),Z5737,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z2291 37),Z6770,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7637,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1426 91),Z5865,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,Z6920,Z2437,Z2437⟩,⟨Z3204,Z7806,Z3204,Z3204⟩⟩,⟨⟨(R Z723 u74 74),Z4994,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1620,Z6096,Z1620,Z1620⟩,⟨(R Z2641 u116 116),Z7293,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3319⟩,⟨⟨Z925,(R Z5198 u36 36),Z925,Z925⟩,⟨(R u37 Z1969 37),Z6504,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2857 u103 103),Z7433,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3690⟩⟩,⟨⟨⟨Z182,(R (R Z4749 u8 8) u72 72),Z182,Z182⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5774 u36 36),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2348,Z6792,Z2348,Z2348⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7673,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4880 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1500,Z5988,Z1500,Z1500⟩,⟨(R u44 Z2453 44),Z6943,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3241,Z7848,Z3241,Z3241⟩⟩,⟨⟨Z773,Z5025,Z773,Z773⟩,⟨Z1648,Z6294,Z1648,Z1648⟩,⟨(R u52 (R Z2671 u36 36) 52),Z7337,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3380⟩,⟨⟨(R u91 Z982 91),(R Z5377 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z2070 57),Z6596,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2875,Z7465,Z2875,Z2875⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u116 116),Z5412,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2207,Z6672,Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z7511,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,(R (R Z4788 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1358 u74 74),Z5818,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2381 u102 102),Z6833,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3144 121),Z7711,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4910,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1536,Z6046,Z1536,Z1536⟩,⟨(R u121 Z2516 121),Z6983,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3276⟩,⟨⟨Z810,Z5052,Z810,Z810⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6366,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2790,Z7375,Z2790,Z2790⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4023 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z5699,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u44 Z2242 44),Z6720,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2945 121),Z7543,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4842 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),Z5847,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,Z6869,Z2415,Z2415⟩,⟨Z3192,Z7782,Z3192,Z3192⟩⟩,⟨⟨Z701,Z4943,Z701,Z701⟩,⟨(R u27 Z1572 27),Z6079,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u98 Z2586 98),Z7014,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3303⟩,⟨⟨(R u65 Z866 65),(R Z5153 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1851,Z6464,Z1851,Z1851⟩,⟨Z2831,Z7405,Z2831,Z2831⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4735 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1182 71),Z5749,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z2310 101),Z6776,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2999,Z7642,Z2999,Z2999⟩⟩,⟨⟨Z596,(R (R (R Z4865 u8 8) u36 36) u72 72),Z596,Z596⟩,⟨(R u91 Z1430 91),Z5870,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2441 44),Z6926,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3208,Z7811,Z3208,Z3208⟩⟩,⟨⟨(R u71 Z752 71),Z5010,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1628,Z6236,Z1628,Z1628⟩,⟨(R u52 Z2648 52),Z7299,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3341⟩,⟨⟨(R Z932 u86 86),Z5282,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6522,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2861,Z7439,Z2861,Z2861⟩,Z3696⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4757 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1252 u72 72),(R Z5780 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2354 u38 38),Z6798,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3101 u108 108),Z7679,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z650,(R (R Z4885 u8 8) u72 72),Z650,Z650⟩,⟨Z1506,Z6000,Z1506,Z1506⟩,⟨Z2464,Z6948,Z2464,Z2464⟩,Z3259⟩,⟨⟨Z781,Z5029,Z781,Z781⟩,⟨Z1652,Z6314,Z1652,Z1652⟩,⟨(R u37 Z2703 37),Z7342,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3417⟩,⟨⟨Z1001,(R Z5381 u36 36),Z1001,Z1001⟩,⟨(R u121 Z2102 121),Z6608,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2879,Z7476,Z2879,Z2879⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z5587,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R Z2219 u108 108),Z6684,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2933 121),Z7517,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4792 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z5825,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,Z6838,Z2389,Z2389⟩,⟨Z3166,Z7722,Z3166,Z3166⟩⟩,⟨⟨(R u10 Z682 10),Z4916,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1547 u86 86),Z6058,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2529 121),Z6989,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3281⟩,⟨⟨Z819,Z5062,Z819,Z819⟩,⟨(R Z1787 u36 36),Z6378,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7386,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4107,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u22 Z1109 22),Z5724,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6726,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2953 57),Z7554,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4850 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z5851,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,Z6875,Z2427,Z2427⟩,⟨Z3196,Z7788,Z3196,Z3196⟩⟩,⟨⟨Z711,Z4947,Z711,Z711⟩,⟨(R u91 Z1586 91),Z6084,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2595 52),Z7025,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3309⟩,⟨⟨(R u22 Z894 22),Z5183,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u37 Z1880 37),Z6476,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2841,Z7410,Z2841,Z2841⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R (R Z4740 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1196 u85 85),(R Z5761 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2317 101),Z6781,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7657,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4869 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u21 Z1461 21),Z5956,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2445,Z6931,Z2445,Z2445⟩,⟨Z3214,Z7834,Z3214,Z3214⟩⟩,⟨⟨(R u71 Z758 71),(R Z5015 u36 36),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1635,Z6258,Z1635,Z1635⟩,⟨(R u52 Z2654 52),Z7308,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3355⟩,⟨⟨Z936,Z5339,Z936,Z936⟩,⟨(R (R Z2036 u8 8) u36 36),Z6570,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u52 Z2866 52),Z7453,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3737⟩⟩,⟨⟨⟨Z247,(R (R Z4761 u8 8) u72 72),Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5786 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2359,Z6804,Z2359,Z2359⟩,⟨(R u57 Z3111 57),Z7686,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z660,(R (R Z4891 u8 8) u72 72),Z660,Z660⟩,⟨Z1510,Z6018,Z1510,Z1510⟩,⟨Z2471,Z6954,Z2471,Z2471⟩,Z3264⟩,⟨⟨Z789,Z5034,Z789,Z789⟩,⟨Z1656,Z6326,Z1656,Z1656⟩,⟨(R u101 Z2732 101),Z7348,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3443⟩,⟨⟨(R u52 Z1009 52),Z5387,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2117,Z6620,Z2117,Z2117⟩,⟨Z2893,Z7481,Z2893,Z2893⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z5643,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u44 Z2226 44),Z6704,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2937 121),Z7531,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4796 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1383 91),Z5831,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2398,Z6853,Z2398,Z2398⟩,⟨Z3175,Z7730,Z3175,Z3175⟩⟩,⟨⟨Z686,Z4928,Z686,Z686⟩,⟨(R Z1552 u86 86),Z6067,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u52 Z2542 52),Z7003,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3285⟩,⟨⟨Z826,Z5084,Z826,Z826⟩,⟨Z1811,Z6396,Z1811,Z1811⟩,⟨Z2808,Z7391,Z2808,Z2808⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4583 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1114 22),Z5729,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u37 Z2284 37),Z6764,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2975 121),Z7559,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4855 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),Z5857,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u103 103),Z6882,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3200,Z7795,Z3200,Z3200⟩⟩,⟨⟨(R Z718 u74 74),Z4972,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1596 91),Z6092,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2604 52),Z7030,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3313⟩,⟨⟨Z911,Z5189,Z911,Z911⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6488,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2850,Z7428,Z2850,Z2850⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4744 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1232,(R Z5767 u36 36),Z1232,Z1232⟩,⟨Z2329,Z6787,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7662,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z618,(R (R Z4874 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1494 u85 85),Z5972,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2449,Z6937,Z2449,Z2449⟩,⟨Z3231,Z7841,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z764 71),(R Z5020 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1643,Z6272,Z1643,Z1643⟩,⟨(R u52 Z2662 52),Z7317,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3373⟩,⟨⟨(R u91 Z973 91),Z5362,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6582,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u52 Z2870 52),Z7459,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3746⟩⟩,⟨⟨⟨(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102),(R (R Z4775 u8 8) u72 72),(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102),(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102)⟩,⟨Z1307,Z5791,Z1307,Z1307⟩,⟨Z2367,Z6821,Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z7700,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4899 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u22 Z1515 22),Z6026,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2481,Z6971,Z2481,Z2481⟩,Z3268⟩,⟨⟨(R Z799 u8 8),Z5039,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6338,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2748 u85 85),Z7364,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3449⟩,⟨⟨Z1026,Z5398,Z1026,Z1026⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6628,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2900,Z7488,Z2900,Z2900⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u116 116),Z5405,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2170,Z6666,Z2170,Z2170⟩,⟨(R Z2908 u116 116),Z7507,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4782 u8 8) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1354 u74 74),Z5812,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2377 u102 102),Z6828,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3138 121),Z7707,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z674,Z4904,Z674,Z674⟩,⟨Z1529,Z6042,Z1529,Z1529⟩,⟨(R Z2486 u108 108),Z6979,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3273⟩,⟨⟨Z804,Z5047,Z804,Z804⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6348,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2780,Z7371,Z2780,Z2780⟩,Z3473⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3888,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u22 (R u21 Z1102 21) 22),(R Z5670 u36 36),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u44 Z2235 44),Z6716,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2942 121),Z7538,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z512,(R (R Z4831 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1389 91),Z5839,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,Z6860,Z2407,Z2407⟩,⟨Z3186,Z7773,Z3186,Z3186⟩⟩,⟨⟨Z691,Z4938,Z691,Z691⟩,⟨(R u27 Z1565 27),Z6072,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2577 98),Z7010,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3293⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5141,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6461,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2827,Z7400,Z2827,Z2827⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4731,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1163 21),Z5744,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2299,Z6771,Z2299,Z2299⟩,⟨(R u121 Z2980 121),Z7638,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1427 91),Z5866,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,Z6921,Z2438,Z2438⟩,⟨Z3205,Z7807,Z3205,Z3205⟩⟩,⟨⟨Z724,Z4998,Z724,Z724⟩,⟨Z1621,Z6098,Z1621,Z1621⟩,⟨(R Z2642 u116 116),Z7295,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3321⟩,⟨⟨Z929,Z5199,Z929,Z929⟩,⟨(R u37 Z1970 37),Z6512,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2858 u103 103),Z7435,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3691⟩⟩,⟨⟨⟨Z187,(R (R Z4750 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1249 u86 86),(R Z5775 u36 36),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R Z2350 u38 38),Z6794,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3091,Z7675,Z3091,Z3091⟩⟩,⟨⟨Z645,(R (R Z4882 u8 8) u72 72),Z645,Z645⟩,⟨Z1501,Z5994,Z1501,Z1501⟩,⟨(R u44 Z2454 44),Z6944,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3245,Z7852,Z3245,Z3245⟩⟩,⟨⟨Z777,Z5026,Z777,Z777⟩,⟨Z1649,Z6302,Z1649,Z1649⟩,⟨(R u52 (R Z2672 u36 36) 52),Z7338,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3412⟩,⟨⟨Z985,(R Z5378 u36 36),Z985,Z985⟩,⟨(R u121 Z2093 121),Z6598,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2876 52),Z7466,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u116 116),Z5414,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2209,Z6678,Z2209,Z2209⟩,⟨(R u121 Z2930 121),Z7513,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1363 27),Z5819,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2382,Z6834,Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z7718,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4912,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1538,Z6048,Z1538,Z1538⟩,⟨(R u121 Z2519 121),Z6984,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3277⟩,⟨⟨Z813,Z5053,Z813,Z813⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6368,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2800 u102 102),Z7376,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3539⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4035 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u22 Z1106 22),(R Z5715 u36 36),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6722,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2946,Z7544,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4843 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z5848,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,Z6871,Z2418,Z2418⟩,⟨Z3193,Z7784,Z3193,Z3193⟩⟩,⟨⟨Z705,Z4944,Z705,Z705⟩,⟨(R u91 Z1580 91),Z6080,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2587 98),Z7015,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3304⟩,⟨⟨(R u65 Z872 65),(R Z5154 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u98 Z1857 98),Z6470,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2832,Z7406,Z2832,Z2832⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4737 u8 8) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1184 71),Z5750,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z2311 101),Z6777,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7652,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z608,(R (R (R Z4866 u8 8) u36 36) u72 72),Z608,Z608⟩,⟨Z1446,Z5871,Z1446,Z1446⟩,⟨(R u44 Z2442 44),Z6927,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3209,Z7815,Z3209,Z3209⟩⟩,⟨⟨Z753,Z5011,Z753,Z753⟩,⟨Z1629,Z6238,Z1629,Z1629⟩,⟨(R u52 Z2649 52),Z7301,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3351⟩,⟨⟨Z933,Z5292,Z933,Z933⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6524,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2862,Z7441,Z2862,Z2862⟩,Z3726⟩⟩,⟨⟨⟨Z191,(R (R (R Z4758 u8 8) u36 36) u72 72),Z191,Z191⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5781 u36 36),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2355 u38 38),Z6800,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7680,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z654,(R (R Z4886 u8 8) u72 72),Z654,Z654⟩,⟨Z1507,Z6006,Z1507,Z1507⟩,⟨Z2465,Z6950,Z2465,Z2465⟩,Z3260⟩,⟨⟨Z783,Z5031,Z783,Z783⟩,⟨Z1653,Z6316,Z1653,Z1653⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7344,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3420⟩,⟨⟨(R u52 Z1002 52),Z5382,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u121 Z2106 121),Z6610,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2887,Z7477,Z2887,Z2887⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1053 21),Z5596,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z2220 u108 108),Z6686,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2934 121),Z7519,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4793 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1380 91),Z5828,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,Z6848,Z2392,Z2392⟩,⟨Z3172,Z7724,Z3172,Z3172⟩⟩,⟨⟨(R u10 Z683 10),Z4917,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1548 u86 86),Z6060,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2532 121),Z6990,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3282⟩,⟨⟨Z822,Z5066,Z822,Z822⟩,⟨(R Z1788 u36 36),Z6382,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7387,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3574⟩⟩,⟨⟨⟨Z88,(R Z4515 u36 36),Z88,Z88⟩,⟨(R u22 Z1110 22),Z5725,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6728,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2956 57),Z7555,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4851 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),Z5852,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2429 u103 103),Z6876,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3197,Z7789,Z3197,Z3197⟩⟩,⟨⟨Z712,Z4948,Z712,Z712⟩,⟨(R u91 Z1590 91),Z6089,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2597 52),Z7026,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3310⟩,⟨⟨(R u22 Z896 22),Z5184,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u37 Z1885 37),Z6481,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2843,Z7423,Z2843,Z2843⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1201,(R Z5763 u36 36),Z1201,Z1201⟩,⟨(R u101 Z2320 101),Z6782,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7658,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4870 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1470,Z5966,Z1470,Z1470⟩,⟨(R u44 Z2446 44),Z6932,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3219,Z7835,Z3219,Z3219⟩⟩,⟨⟨(R u71 Z759 71),(R Z5016 u36 36),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1640,Z6262,Z1640,Z1640⟩,⟨(R u52 Z2656 52),Z7309,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3357⟩,⟨⟨(R u27 Z941 27),Z5348,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6572,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2867,Z7455,Z2867,Z2867⟩,Z3742⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4763 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5787 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2361,Z6805,Z2361,Z2361⟩,⟨(R u57 Z3112 57),Z7687,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4894 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u22 Z1511 22),Z6020,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2475,Z6956,Z2475,Z2475⟩,Z3265⟩,⟨⟨Z793,Z5035,Z793,Z793⟩,⟨Z1657,Z6328,Z1657,Z1657⟩,⟨(R u101 Z2734 101),Z7350,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3445⟩,⟨⟨Z1016,Z5390,Z1016,Z1016⟩,⟨(R u44 Z2118 44),Z6622,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2894,Z7482,Z2894,Z2894⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3879,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z5644,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u44 Z2227 44),Z6706,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2938 121),Z7533,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4797 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1384 91),Z5832,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6854,Z2401,Z2401⟩,⟨Z3178,Z7731,Z3178,Z3178⟩⟩,⟨⟨Z687,Z4929,Z687,Z687⟩,⟨(R u27 Z1554 27),Z6068,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2552 52),Z7004,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3288⟩,⟨⟨(R Z827 u72 72),Z5085,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6398,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2811,Z7395,Z2811,Z2811⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4659,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1115 22),Z5734,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u37 Z2285 37),Z6765,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2976 121),Z7560,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z560,(R (R Z4856 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1423 91),Z5859,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),Z6883,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3201,Z7796,Z3201,Z3201⟩⟩,⟨⟨(R Z719 u74 74),Z4980,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1597 91),Z6093,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,Z7034,Z2632,Z2632⟩,Z3314⟩,⟨⟨Z913,Z5190,Z913,Z913⟩,⟨(R u37 Z1959 37),Z6490,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2853 u103 103),Z7429,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3668⟩⟩,⟨⟨⟨Z175,(R (R Z4746 u8 8) u72 72),Z175,Z175⟩,⟨Z1234,(R Z5769 u36 36),Z1234,Z1234⟩,⟨Z2341,Z6788,Z2341,Z2341⟩,⟨Z3052,Z7664,Z3052,Z3052⟩⟩,⟨⟨Z621,(R (R Z4876 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1495 u85 85),Z5974,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2450,Z6938,Z2450,Z2450⟩,⟨Z3233,Z7842,Z3233,Z3233⟩⟩,⟨⟨(R u71 Z765 71),Z5021,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1644,Z6274,Z1644,Z1644⟩,⟨(R u52 Z2665 52),Z7332,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3375⟩,⟨⟨(R u91 Z977 91),(R Z5373 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6590,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u52 Z2871 52),Z7460,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3747⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102),(R (R Z4776 u8 8) u72 72),(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102),(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102)⟩,⟨(R u10 Z1324 10),Z5793,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2368,Z6823,Z2368,Z2368⟩,⟨(R u57 Z3124 57),Z7702,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4900 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u22 Z1517 22),Z6028,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2482 u108 108),Z6973,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3269⟩,⟨⟨Z800,Z5041,Z800,Z800⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6340,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2753,Z7365,Z2753,Z2753⟩,Z3469⟩,⟨⟨Z1027,Z5399,Z1027,Z1027⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6654,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨Z2901,Z7501,Z2901,Z2901⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1038 u116 116),Z5408,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u44 Z2175 44),Z6668,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2910 u116 116),Z7509,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R Z4783 u8 8) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1356 u74 74),Z5813,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2379 u102 102),Z6830,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3142 121),Z7709,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z675,Z4908,Z675,Z675⟩,⟨Z1530,Z6043,Z1530,Z1530⟩,⟨(R Z2487 u108 108),Z6980,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3274⟩,⟨⟨Z807,Z5048,Z807,Z807⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6354,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2781,Z7372,Z2781,Z2781⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3891,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z5674,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u44 Z2236 44),Z6717,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2943 121),Z7540,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4838 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),Z5844,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z6861,Z2411,Z2411⟩,⟨Z3187,Z7774,Z3187,Z3187⟩⟩,⟨⟨Z699,Z4941,Z699,Z699⟩,⟨(R u27 Z1566 27),Z6077,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2584 98),Z7011,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3300⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5144,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u98 Z1845 98),Z6462,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2829,Z7402,Z2829,Z2829⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4733 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u7 7),Z5747,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z2304 101),Z6773,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2981 121),Z7640,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1428 91),Z5867,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2439,Z6923,Z2439,Z2439⟩,⟨Z3206,Z7809,Z3206,Z3206⟩⟩,⟨⟨Z728,Z5005,Z728,Z728⟩,⟨Z1622,Z6100,Z1622,Z1622⟩,⟨(R Z2644 u116 116),Z7296,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3326⟩,⟨⟨(R Z930 u86 86),Z5201,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1972 37),Z6514,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2859,Z7436,Z2859,Z2859⟩,Z3692⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4755 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1250 u72 72) u86 86),(R Z5776 u36 36),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R Z2351 u38 38),Z6795,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7676,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z647,(R (R Z4883 u8 8) u72 72),Z647,Z647⟩,⟨(R u22 Z1502 22),Z5996,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2455,Z6945,Z2455,Z2455⟩,Z3247⟩,⟨⟨Z778,Z5027,Z778,Z778⟩,⟨Z1650,Z6304,Z1650,Z1650⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7340,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3413⟩,⟨⟨Z989,(R Z5379 u36 36),Z989,Z989⟩,⟨(R u121 Z2096 121),Z6600,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u52 Z2877 52),Z7467,(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u22 (R u21 Z1043 21) 22),Z5568,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨Z2214,Z6680,Z2214,Z2214⟩,⟨(R u121 Z2931 121),Z7514,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4790 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),Z5820,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2385,Z6836,Z2385,Z2385⟩,⟨(R u121 Z3150 121),Z7720,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,Z4913,Z680,Z680⟩,⟨Z1539,Z6054,Z1539,Z1539⟩,⟨(R u121 Z2523 121),Z6986,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3278⟩,⟨⟨Z815,Z5054,Z815,Z815⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨(R (R Z2802 u86 86) u102 102),Z7383,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4047 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1107 22),Z5721,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6723,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2947 57),Z7545,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4846 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,Z5849,Z1394,Z1394⟩,⟨Z2421,Z6872,Z2421,Z2421⟩,⟨Z3194,Z7785,Z3194,Z3194⟩⟩,⟨⟨Z706,Z4945,Z706,Z706⟩,⟨(R u91 Z1584 91),Z6081,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2589 u116 116),Z7022,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3306⟩,⟨⟨(R Z878 u85 85),Z5165,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6472,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2836,Z7408,Z2836,Z2836⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4738 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u71 Z1193 71),Z5751,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z2313 101),Z6778,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7654,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z612 u74 74),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1447,Z5946,Z1447,Z1447⟩,⟨Z2443,Z6929,Z2443,Z2443⟩,⟨Z3210,Z7816,Z3210,Z3210⟩⟩,⟨⟨Z754,(R Z5013 u36 36),Z754,Z754⟩,⟨Z1630,Z6246,Z1630,Z1630⟩,⟨(R u52 Z2651 52),Z7304,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3352⟩,⟨⟨(R Z934 u86 86),Z5337,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6530,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u52 Z2864 52),Z7442,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3727⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4759 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5782 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,Z6801,Z2356,Z2356⟩,⟨(R (R Z3103 u108 108) u116 116),Z7681,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z656,(R (R Z4887 u8 8) u72 72),Z656,Z656⟩,⟨(R u22 Z1508 22),Z6010,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2469,Z6951,Z2469,Z2469⟩,Z3262⟩,⟨⟨Z784,Z5032,Z784,Z784⟩,⟨Z1654,Z6318,Z1654,Z1654⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7345,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3427⟩,⟨⟨(R u52 Z1005 52),Z5383,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2109 121),Z6612,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2888,Z7478,Z2888,Z2888⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5604,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2221 u108 108),Z6688,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2935 121),Z7520,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z472 10),(R (R Z4794 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1381 91),Z5829,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2394,Z6850,Z2394,Z2394⟩,⟨Z3173,Z7725,Z3173,Z3173⟩⟩,⟨⟨(R u10 Z684 10),Z4918,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1549,Z6065,Z1549,Z1549⟩,⟨(R Z2537 u97 97),Z6991,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3283⟩,⟨⟨(R Z824 u72 72),(R Z5078 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1799,Z6390,Z1799,Z1799⟩,⟨Z2806,Z7389,Z2806,Z2806⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4563 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1111 22),Z5727,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2276,Z6729,Z2276,Z2276⟩,⟨(R u121 Z2973 121),Z7556,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4852 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z5853,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2430 u103 103),Z6877,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3198,Z7790,Z3198,Z3198⟩⟩,⟨⟨Z713,Z4949,Z713,Z713⟩,⟨(R u91 Z1591 91),Z6090,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2600 52),Z7028,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3311⟩,⟨⟨Z898,Z5187,Z898,Z898⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6482,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2845,Z7425,Z2845,Z2845⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4742 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u22 Z1212 22),(R Z5764 u36 36),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u101 Z2322 101),Z6784,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7659,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4872 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1476,Z5968,Z1476,Z1476⟩,⟨(R u44 Z2447 44),Z6934,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3221,Z7836,Z3221,Z3221⟩⟩,⟨⟨Z760,(R Z5017 u36 36),Z760,Z760⟩,⟨Z1641,Z6264,Z1641,Z1641⟩,⟨(R u52 Z2658 52),Z7312,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3359⟩,⟨⟨(R u91 Z967 91),Z5354,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2054,Z6578,Z2054,Z2054⟩,⟨Z2868,Z7456,Z2868,Z2868⟩,Z3743⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R (R Z4765 u8 8) u72 72),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5789,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2362,Z6818,Z2362,Z2362⟩,⟨(R u57 Z3116 57),Z7697,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4895 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1513,Z6022,Z1513,Z1513⟩,⟨Z2476,Z6957,Z2476,Z2476⟩,Z3266⟩,⟨⟨Z796,Z5037,Z796,Z796⟩,⟨Z1658,Z6330,Z1658,Z1658⟩,⟨(R u101 Z2738 101),Z7351,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3446⟩,⟨⟨Z1018,Z5392,Z1018,Z1018⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6624,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨Z2895,Z7486,Z2895,Z2895⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z5647,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u44 Z2229 44),Z6710,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2939 121),Z7534,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4798 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1385 91),Z5834,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,Z6855,Z2403,Z2403⟩,⟨Z3179,Z7732,Z3179,Z3179⟩⟩,⟨⟨(R u10 Z688 10),Z4930,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1558 27),Z6069,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2554 52),Z7006,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3290⟩,⟨⟨(R Z828 u72 72),Z5115,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6450,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2815,Z7396,Z2815,Z2815⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4671,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z5735,Z1148,Z1148⟩,⟨(R u37 Z2287 37),Z6767,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2977 121),Z7634,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z565,(R (R Z4857 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1424 91),Z5863,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z6917,Z2435,Z2435⟩,⟨Z3202,Z7803,Z3202,Z3202⟩⟩,⟨⟨(R Z720 u74 74),(R Z4981 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1598 91),Z6094,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2633,Z7035,Z2633,Z2633⟩,Z3315⟩,⟨⟨Z918,Z5191,Z918,Z918⟩,⟨(R u37 Z1960 37),Z6492,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2855 u103 103),Z7431,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3670⟩⟩,⟨⟨⟨Z176,(R (R Z4747 u8 8) u72 72),Z176,Z176⟩,⟨Z1236,(R Z5770 u36 36),Z1236,Z1236⟩,⟨Z2342,Z6790,Z2342,Z2342⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7665,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4878 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),Z5982,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2451,Z6940,Z2451,Z2451⟩,⟨Z3234,Z7846,Z3234,Z3234⟩⟩,⟨⟨(R u71 Z768 71),Z5022,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1646,Z6276,Z1646,Z1646⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7334,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3376⟩,⟨⟨(R u91 Z979 91),(R Z5374 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6592,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u52 Z2872 52),Z7462,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3749⟩⟩,⟨⟨⟨(R u71 Z343 71),(R (R Z4777 u8 8) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1329,Z5798,Z1329,Z1329⟩,⟨Z2371,Z6824,Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z7703,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,(R (R Z4901 u8 8) u72 72),Z671,Z671⟩,⟨(R u22 Z1518 22),Z6038,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2483 u108 108),Z6974,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3270⟩,⟨⟨(R Z801 u8 8),Z5042,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u98 Z1752 98),Z6342,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u22 Z2766 22),Z7367,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3470⟩,⟨⟨Z1029,Z5400,Z1029,Z1029⟩,⟨(R u98 Z2148 98),Z6656,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2905,Z7503,Z2905,Z2905⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1039 u116 116),Z5409,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 Z2177 44),Z6670,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R Z2911 u116 116),Z7510,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4786 u8 8) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R Z1357 u74 74),Z5816,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2380 u102 102),Z6831,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3143 121),Z7710,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4909,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1532,Z6044,Z1532,Z1532⟩,⟨Z2511,Z6981,Z2511,Z2511⟩,Z3275⟩,⟨⟨Z809,Z5051,Z809,Z809⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6356,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2784,Z7374,Z2784,Z2784⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3979 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z5677,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u44 Z2239 44),Z6719,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2944 121),Z7541,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z534,(R (R Z4840 u8 8) u72 72),Z534,Z534⟩,⟨(R u91 Z1391 91),Z5845,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,Z6862,Z2412,Z2412⟩,⟨Z3188,Z7775,Z3188,Z3188⟩⟩,⟨⟨Z700,(R Z4942 u36 36),Z700,Z700⟩,⟨(R u27 Z1571 27),Z6078,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,Z7013,Z2585,Z2585⟩,Z3302⟩,⟨⟨(R u65 Z859 65),(R Z5152 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z1848 98),Z6463,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2830,Z7403,Z2830,Z2830⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4734 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1180 71),Z5748,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z2307 101),Z6774,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2982 121),Z7641,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1429 91),Z5869,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2440 44),Z6924,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3207,Z7810,Z3207,Z3207⟩⟩,⟨⟨Z751,Z5008,Z751,Z751⟩,⟨Z1626,Z6234,Z1626,Z1626⟩,⟨(R Z2645 u116 116),Z7298,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3339⟩,⟨⟨(R Z931 u86 86),Z5261,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z2011,Z6516,Z2011,Z2011⟩,⟨(R u52 Z2860 52),Z7438,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3694⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4756 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z5779 u36 36),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R Z2353 u38 38),Z6797,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3100 u116 116),Z7677,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z648,(R (R Z4884 u8 8) u72 72),Z648,Z648⟩,⟨(R u22 Z1505 22),Z5998,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2463,Z6947,Z2463,Z2463⟩,Z3258⟩,⟨⟨Z780,Z5028,Z780,Z780⟩,⟨Z1651,Z6308,Z1651,Z1651⟩,⟨Z2700,Z7341,Z2700,Z2700⟩,Z3415⟩,⟨⟨(R u52 Z999 52),(R Z5380 u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u121 Z2100 121),Z6606,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u52 Z2878 52),Z7474,(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5569,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R Z2217 u108 108),Z6682,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2932 121),Z7516,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4791 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),Z5822,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,Z6837,Z2388,Z2388⟩,⟨Z3158,Z7721,Z3158,Z3158⟩⟩,⟨⟨Z681,Z4914,Z681,Z681⟩,⟨Z1542,Z6056,Z1542,Z1542⟩,⟨(R u121 Z2525 121),Z6987,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3279⟩,⟨⟨Z816,Z5055,Z816,Z816⟩,⟨(R Z1786 u36 36),Z6372,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7385,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3570⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4095,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u22 Z1108 22),Z5723,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6725,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 Z2952 57),Z7552,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4847 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z5850,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2424,Z6873,Z2424,Z2424⟩,⟨Z3195,Z7786,Z3195,Z3195⟩⟩,⟨⟨Z707,Z4946,Z707,Z707⟩,⟨(R u91 Z1585 91),Z6082,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,Z7024,Z2594,Z2594⟩,Z3307⟩,⟨⟨Z883,Z5173,Z883,Z883⟩,⟨(R u37 Z1879 37),Z6474,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2839,Z7409,Z2839,Z2839⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4739 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u71 Z1194 71),(R Z5757 u36 36),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z2316 101),Z6779,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7655,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4868 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u21 Z1455 21),Z5954,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2444,Z6930,Z2444,Z2444⟩,⟨Z3211,Z7817,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z755 71),(R Z5014 u36 36),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1632,Z6248,Z1632,Z1632⟩,⟨(R u52 Z2652 52),Z7305,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3353⟩,⟨⟨(R Z935 u86 86),Z5338,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6532,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u52 Z2865 52),Z7443,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3729⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4760 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5783 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2358,Z6803,Z2358,Z2358⟩,⟨(R u57 Z3106 57),Z7685,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z657,(R (R Z4888 u8 8) u72 72),Z657,Z657⟩,⟨(R u22 Z1509 22),Z6012,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2470,Z6953,Z2470,Z2470⟩,Z3263⟩,⟨⟨Z787,Z5033,Z787,Z787⟩,⟨Z1655,Z6320,Z1655,Z1655⟩,⟨(R u101 Z2729 101),Z7347,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3441⟩,⟨⟨(R u52 Z1008 52),Z5385,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z2112 u97 97),Z6618,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2889,Z7480,Z2889,Z2889⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z5621,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u44 Z2224 44),Z6702,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2936 121),Z7521,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4795 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1382 91),Z5830,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2395,Z6851,Z2395,Z2395⟩,⟨Z3174,Z7726,Z3174,Z3174⟩⟩,⟨⟨Z685,Z4920,Z685,Z685⟩,⟨(R Z1550 u86 86),Z6066,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,Z7001,Z2541,Z2541⟩,Z3284⟩,⟨⟨(R Z825 u72 72),Z5083,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1800,Z6394,Z1800,Z1800⟩,⟨Z2807,Z7390,Z2807,Z2807⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4575 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1112 22),Z5728,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u37 Z2278 37),Z6730,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2974 121),Z7558,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4854 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z5854,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u103 103),Z6881,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3199,Z7794,Z3199,Z3199⟩⟩,⟨⟨Z717,Z4951,Z717,Z717⟩,⟨(R u91 Z1592 91),Z6091,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2601 52),Z7029,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3312⟩,⟨⟨(R u22 Z901 22),Z5188,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u101 Z1901 101),Z6484,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2847,Z7426,Z2847,Z2847⟩,Z3665⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4743 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u22 Z1216 22),(R Z5765 u36 36),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2325,Z6785,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7661,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4873 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1483,Z5970,Z1483,Z1483⟩,⟨(R u44 Z2448 44),Z6935,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3225,Z7840,Z3225,Z3225⟩⟩,⟨⟨(R u71 Z761 71),(R Z5018 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1642,Z6270,Z1642,Z1642⟩,⟨(R u52 Z2660 52),Z7314,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3372⟩,⟨⟨(R u91 Z971 91),Z5359,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2058 u102 102) u103 103),Z6580,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2869,Z7458,Z2869,Z2869⟩,Z3745⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4766 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5790,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,Z6820,Z2365,Z2365⟩,⟨(R u57 Z3117 57),Z7699,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4898 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u22 Z1514 22),Z6024,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2477,Z6958,Z2477,Z2477⟩,Z3267⟩,⟨⟨(R Z798 u8 8),Z5038,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6332,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),Z7362,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3447⟩,⟨⟨Z1021,Z5394,Z1021,Z1021⟩,⟨(R u44 Z2129 44),Z6626,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2899,Z7487,Z2899,Z2899⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3881,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z5648,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u44 Z2230 44),Z6712,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2940 121),Z7536,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4826 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1387 91),Z5836,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z6857,Z2404,Z2404⟩,⟨Z3180,Z7770,Z3180,Z3180⟩⟩,⟨⟨(R u10 Z689 10),Z4933,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1560 27),Z6070,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2573 98),Z7007,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3291⟩,⟨⟨(R Z829 u72 72),Z5125,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6452,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2817,Z7397,Z2817,Z2817⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u21 Z1152 21),Z5736,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z2290 37),Z6768,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),Z7635,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4858 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1425 91),Z5864,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2436 44),Z6918,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3203,Z7805,Z3203,Z3203⟩⟩,⟨⟨(R Z722 u74 74),Z4991,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1606,Z6095,Z1606,Z1606⟩,⟨Z2636,Z7036,Z2636,Z2636⟩,Z3316⟩,⟨⟨Z924,Z5192,Z924,Z924⟩,⟨(R u37 Z1961 37),Z6502,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2856 u103 103),Z7432,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3689⟩⟩,⟨⟨⟨Z181,(R (R Z4748 u8 8) u72 72),Z181,Z181⟩,⟨Z1245,(R Z5771 u36 36),Z1245,Z1245⟩,⟨Z2345,Z6791,Z2345,Z2345⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7666,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4879 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z5984,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2452 44),Z6941,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3240,Z7847,Z3240,Z3240⟩⟩,⟨⟨(R u71 Z770 71),Z5023,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1647,Z6286,Z1647,Z1647⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7335,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3378⟩,⟨⟨(R u91 Z980 91),(R Z5376 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2064,Z6594,Z2064,Z2064⟩,⟨Z2873,Z7463,Z2873,Z2873⟩,Z3750⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R Z4778 u8 8) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1344,Z5799,Z1344,Z1344⟩,⟨Z2374,Z6826,Z2374,Z2374⟩,⟨(R u121 Z3136 121),Z7704,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4902 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u22 Z1520 22),Z6040,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2484 u108 108),Z6976,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3271⟩,⟨⟨(R Z802 u8 8),Z5043,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u98 Z1753 98),Z6344,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u22 Z2771 22),Z7368,(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3471⟩,⟨⟨Z1032,Z5403,Z1032,Z1032⟩,⟨(R u98 Z2160 98),Z6662,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2906 u116 116),Z7504,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37264 ok37264)
