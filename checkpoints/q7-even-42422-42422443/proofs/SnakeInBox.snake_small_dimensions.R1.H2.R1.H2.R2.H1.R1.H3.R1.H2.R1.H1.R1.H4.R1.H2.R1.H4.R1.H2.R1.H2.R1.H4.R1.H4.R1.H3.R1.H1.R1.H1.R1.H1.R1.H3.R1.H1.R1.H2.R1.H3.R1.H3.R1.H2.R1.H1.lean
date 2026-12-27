import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s40616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 8781496945983028166692) (lf 57349)) (node (lf 59926672416805) (lf 8264979098121896673304) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 8855473100950141190230) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 7305703361494888349704) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10470137988) (lf 3178861) (lf 8781650092559614853200) (lf 10470137988)) (node (lf 434227) (lf 9297969746852769595420) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 990890333708189708) (lf 6376087635) (lf 6376087635)) (node (lf 1859763) (lf 7674584201973245181964) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069837) (lf 136349911810076) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126003273486450842) (lf 8855392010868080934952) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 135805658841120) (lf 1843297) (lf 1843297)) (node (lf 141304224768221) (lf 122056797306916) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 8265006131814288850990) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 1153042462899437660) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304358772929) (lf 8707755000186771390490) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335443) (lf 3350935) (lf 9445732855025110859812) (lf 1335443)) (node (lf 130303739076749) (lf 8265096191712208519192) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839688) (lf 9150666050922397696102) (lf 16107839688) (lf 16107839688)) (node (lf 7584211053) (lf 8707800026287440527368) (lf 7584211053) (lf 7584211053))) (node (node (lf 5838675991) (lf 3539315) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675520925874) (lf 8486529180390187106332) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 12013928496) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549861) (lf 8781496932788888633356) (lf 16980549861) (lf 16980549861))) (node (node (lf 120958896808076) (lf 123156577386536) (lf 120958896808076) (lf 120958896808076)) (node (lf 35738221912093) (lf 9150620980841263448104) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313249) (lf 1062947929356861476) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131196) (lf 130854501072956) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15503532199) (lf 131956831289446) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728441) (lf 1135017069743407162) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621361843396968488) (lf 7305541231908302716936) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3195139) (lf 891802890870751264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 8781713125362212110384) (lf 4764917767)) (node (lf 16040452263) (lf 9150611964845915668504) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 1112479277041090568) (lf 16443482325) (lf 16443482325)) (node (lf 7583965233) (lf 96766418878476) (lf 7583965233) (lf 7583965233))) (node (node (lf 3825410057) (lf 1080958476085649452) (lf 3825410057) (lf 3825410057)) (node (lf 1368215) (lf 9150359772062875484200) (lf 1368215) (lf 1368215)) (node (lf 1135030266232520916) (lf 16577822828) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141303956283577) (lf 9445723834631716569100) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 53330676293663) (lf 131952938975276) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 9297996777246626889772) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 1112510066856788028) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 129757271130206) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97318121824393) (lf 8486204919017992585240) (lf 97318121824393) (lf 97318121824393)) (node (lf 14228717700) (lf 9150620994035402981440) (lf 14228717700) (lf 14228717700)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613)) (node (lf 3326221) (lf 1071960072789655584) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972293469052932) (lf 3195229) (lf 8781587036667273412678) (lf 1188972293469052932)) (node (lf 97318524526761) (lf 9150341751067296202780) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167513) (lf 1112519958971924488) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011597390000) (lf 8707556834106585333772) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526441) (lf 7896071247040891846696) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 98417296834592) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816699) (lf 130852219371546) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 8855446056262632734764) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497681061) (lf 1153057307581481030) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590881) (lf 7674584209669826576410) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1342130966965370924) (lf 6641602569237720039448) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 126458200121478) (lf 1117019164847833190) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057823917) (lf 891787497707929608) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195173) (lf 1153042459476590624) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 8707755005684329529380) (lf 155655)) (node (lf 33538124849165) (lf 8265006119719660945432) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920488879407095878) (lf 9372062999808240975958) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 132507192058031) (lf 8781442887394336833544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745353863) (lf 3342701) (lf 9445804936808404729936) (lf 11745353863)) (node (lf 1532083) (lf 9297996768450533867548) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 1112518859728715788) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 8781388846397831544844) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384602653) (lf 117658348077086) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026797) (lf 8855401018067335692328) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051105) (lf 1112485875990003748) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067049149) (lf 108863462883376) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221944865) (lf 9297996781644673400884) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584145509) (lf 1153043562411065438) (lf 7584145509) (lf 7584145509)) (node (lf 141304224686273) (lf 8191291202118238208026) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 8191246178216592326704) (lf 2483101701)) (node (lf 1062946280693858444) (lf 9371900836136794882072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 9372063014101892137072) (lf 14430150867) (lf 14430150867)) (node (lf 8657969263) (lf 8707854069482969071624) (lf 8657969263) (lf 8657969263))) (node (node (lf 14429659287) (lf 3219847) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 9150620974244193681436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492372788973043740) (lf 12617441340) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547829) (lf 8191246158425383026700) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613844549654) (lf 136350717116456) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723570810925) (lf 9372026945722454507560) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010214945) (lf 1112497971423395888) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872510601273245884) (lf 122059079008326) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503581351) (lf 139654083887216) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 1135017070146060352) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 8707493781512778776584) (lf 7449976939) (lf 7449976939)) (node (lf 3383707) (lf 1062939679260966944) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3211601) (lf 8707755018878469062716) (lf 13355786375)) (node (lf 62125695688749) (lf 9298239960631389061144) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376054855) (lf 891811141637423112) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107185) (lf 120955675049996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101165338640520) (lf 92369177608216) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515577) (lf 9297942731852075089960) (lf 1515577) (lf 1515577)) (node (lf 1135030266232471708) (lf 16577839214) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 136905708437688) (lf 8781713105571002810380) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10625612834976808796184) (lf 126455514972206) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557073053) (lf 8855301941074556616748) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789603) (lf 936857586157355078) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 140753327095916) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101716705222793) (lf 8264852997332330070040) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 6051225685288554807304) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277083) (lf 999907975236206624) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900803497552822404) (lf 3342685) (lf 8781641079862801956934) (lf 900803497552822404)) (node (lf 132503030849705) (lf 900814493943431196) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967253) (lf 16577036300) (lf 8120967253) (lf 8120967253)) (node (lf 2056437) (lf 792710503452639244) (lf 2056437) (lf 2056437))) (node (node (lf 120407194820755) (lf 92369446043676) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622825) (lf 9150449844055423057960) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195679) (lf 135802302988320) (lf 123710025195679) (lf 123710025195679)) (node (lf 68727732019293) (lf 13288128544) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88255274414894044227608610) (lf 131954281152576) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341807) (lf 8486529189186280128556) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 1112518864292118608) (lf 15906676901) (lf 15906676901)) (node (lf 70926621089889) (lf 8781388854094412939290) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 3288703013) (lf 8264916047727113371672) (lf 3288703013) (lf 3288703013)) (node (lf 114362699792520) (lf 1144050658216755320) (lf 114362699792520) (lf 114362699792520)) (node (lf 1080994218402152620) (lf 1062924286098145288) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3162411) (lf 1071986461069115424) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 8707800041680603316260) (lf 548883)) (node (lf 103915728511141) (lf 9371810764144247308312) (lf 103915728511141) (lf 103915728511141)) (node (lf 184724396580942) (lf 9372026976508780085344) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773485231) (lf 9445579717244617195528) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11678236806) (lf 3285391) (lf 8781713149551467921500) (lf 11678236806)) (node (lf 93091568025198314593337380) (lf 9150449837458353291292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 12013748250) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 8117360102938608271372) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230797) (lf 94569274638376) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 9150593959243499175976) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 936838887815667748) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653533) (lf 129754184122416) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412490009117514285188) (lf 126458870415456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 1135017069340753972) (lf 70922862469153) (lf 70922862469153)) (node (lf 7584145449) (lf 1153052358504087662) (lf 7584145449) (lf 7584145449)) (node (lf 141303956119745) (lf 8707854079378573721626) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1122437) (lf 3227975) (lf 8191291214212866113584) (lf 1122437)) (node (lf 1433647) (lf 9150548914451132366872) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 630578722608611336) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 8781650052977196253192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429708439) (lf 3359103) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 6862963506918730334248) (lf 1515671) (lf 1515671)) (node (lf 123709890977949) (lf 13960110160) (lf 123709890977949) (lf 123709890977949)) (node (lf 974951) (lf 8117504218126684389388) (lf 974951) (lf 974951))) (node (node (lf 14966579351) (lf 98967589650476) (lf 14966579351) (lf 14966579351)) (node (lf 95509714830349899516968988) (lf 7895990184446622285868) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345474257) (lf 1112503468981616688) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138711704186634616894) (lf 120960238452816) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2751782921) (lf 5829873772398985314328) (lf 2751782921) (lf 2751782921)) (node (lf 1153027620096901296) (lf 8855401031261475225664) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 909419) (lf 9127067656) (lf 909419) (lf 909419)) (node (lf 3260681) (lf 936845484885409824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3342673) (lf 8781641074365243818044) (lf 13355901063)) (node (lf 35737416605737) (lf 8264852999531353325596) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 990890333439754248) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347153) (lf 140746884644876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 50031738724379) (lf 102264782405656) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 8855247895680004816936) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 806234503587856410) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 90170288537626) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516209176) (lf 123157382692916) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971885) (lf 1035937877001551916) (lf 139100905971885) (lf 139100905971885)) (node (lf 1053968771944571042) (lf 1112510067527876678) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023841377) (lf 990876586591125530) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 828755251310133384) (lf 7822176175558769311768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736546106338197510) (lf 1117010368754810966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314358828) (lf 7674539163777948139528) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3440927) (lf 990906273405468704) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900812294652502148) (lf 3277151) (lf 8781713137456840015942) (lf 900812294652502148)) (node (lf 132504104607917) (lf 9150359765465805717532) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549291054145634328) (lf 806241099718197260) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056439) (lf 990868890009731084) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952629915) (lf 105563585773596) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124059) (lf 1026930677478359080) (lf 4094124059) (lf 4094124059)) (node (lf 122610245099679) (lf 135803645329440) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727329366109) (lf 15838576672) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 95119098552483) (lf 15034024032) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341855) (lf 8855473077860397006892) (lf 8523341855) (lf 8523341855)) (node (lf 6913024071) (lf 1112519963803762768) (lf 6913024071) (lf 6913024071)) (node (lf 116061638510497148122693696) (lf 8117360110635189665818) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 4094009381) (lf 9297933715856727310360) (lf 4094009381) (lf 4094009381)) (node (lf 745539) (lf 9150548947436481200212) (lf 745539) (lf 745539)) (node (lf 1957999) (lf 6936714436824497684488) (lf 1957999) (lf 1957999)) (node (lf 3309867) (lf 7674638258362913259556) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 8707854084876131860516) (lf 1204357)) (node (lf 130304812916909) (lf 1080973871933161496) (lf 130304812916909) (lf 130304812916909)) (node (lf 184725470445649) (lf 8855473108646722584676) (lf 184725470445649) (lf 184725470445649)) (node (lf 1144046262788374702) (lf 8707754990291166740488) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161240211) (lf 3359091) (lf 9445804944504986124382) (lf 14161240211)) (node (lf 134702859493557) (lf 1117002669220626460) (lf 134702859493557) (lf 134702859493557)) (node (lf 16846119067) (lf 2023456) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 9445525676248111906828) (lf 16980582645) (lf 16980582645))) (node (node (lf 120956816408716) (lf 105564391079976) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723570860061) (lf 8855464068462118993960) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 990890335318802468) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527037) (lf 114361826410556) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3154452519) (lf 139653010145376) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228420168508112928) (lf 7896071256936496496698) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8120999977) (lf 630578716770140168) (lf 8120999977) (lf 8120999977)) (node (lf 9482770506747171569856) (lf 8781713113267584204826) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1105927) (lf 3162443) (lf 8707854091473201627184) (lf 1105927)) (node (lf 11142328850567662002214) (lf 9298167903037351002136) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241820755) (lf 806229004821676040) (lf 6241820755) (lf 6241820755)) (node (lf 70926084186161) (lf 9445804897225986129928) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143619768329) (lf 3473791) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466519) (lf 8264916056523206393896) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 14899634270) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 9445669791436188024844) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749213) (lf 117659287601196) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665325) (lf 7084360466799689891884) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564942032) (lf 1112519961656279088) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358887647) (lf 140751448047696) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288670217) (lf 7084252369413516525592) (lf 3288670217) (lf 3288670217)) (node (lf 15369674953) (lf 9150593972437638709312) (lf 15369674953) (lf 15369674953)) (node (lf 16846266603) (lf 108860778528776) (lf 16846266603) (lf 16846266603)) (node (lf 3195149) (lf 1071953475719790624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188963496369373188) (lf 3277145) (lf 9445804925813288452156) (lf 1188963496369373188)) (node (lf 11215908654132681343016) (lf 900812294920142876) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553853078) (lf 1062947927477813256) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153054011731837136) (lf 7305604284502109274124) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10404369013426501156891) (lf 117657945423896) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526453) (lf 8855274917277769089064) (lf 12953526453) (lf 12953526453)) (node (lf 69825364353055) (lf 1112503467505221658) (lf 69825364353055) (lf 69825364353055)) (node (lf 16980599003) (lf 114359544709146) (lf 16980599003) (lf 16980599003))) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 9150539918246993887276) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7852630117) (lf 1071965570347876403) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808577) (lf 1153006175592382490) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7181131821) (lf 8486258962213521129496) (lf 7181131821) (lf 7181131821)) (node (lf 126458200129735) (lf 1035953272043389028) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104127639781) (lf 8781343808202534502408) (lf 139104127639781) (lf 139104127639781)) (node (lf 3277089) (lf 1153035862406725664) (lf 3277089) (lf 3277089)))) (node (node (node (lf 147337511141389) (lf 3539303) (lf 8707854109065387671632) (lf 147337511141389)) (node (lf 1080961229026328744) (lf 6862999529118679597084) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6376104027) (lf 891811141905858572) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 1152998479010988044) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 138001394393243) (lf 1135017068535447592) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008928926708973726) (lf 135804584968224) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 114852675792889672658288700) (lf 103365099356196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905692565667) (lf 16644636792) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114341567) (lf 9372026947921477763116) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 999920075568562268) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002305) (lf 7305757414586021543962) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7315365933) (lf 8264952076524132401176) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 9150593984532266614870) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 8191093033839028895752) (lf 69826438291503) (lf 69826438291503)) (node (lf 3178801) (lf 8781442902787499622436) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 7674737337554715590692) (lf 155653)) (node (lf 33538393350157) (lf 8855274908481676066840) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 7674638242969750470664) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11543879812) (lf 3195245) (lf 9445732879214366670928) (lf 11543879812)) (node (lf 483379) (lf 7084387479601361141788) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 1112510063635562508) (lf 8255168603) (lf 8255168603)) (node (lf 1728691) (lf 8117306059743079727116) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569883) (lf 138548935098396) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004372998078618) (lf 9150539916047970631720) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338141) (lf 140749501890592) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768189) (lf 129753378816036) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125906229469349) (lf 136353669906516) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 7084387492795500675124) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 1153057309057876060) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304224751857) (lf 8781541976481743814682) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 89070240841860) (lf 3375425) (lf 8707709976285125509168) (lf 89070240841860)) (node (lf 130304812884109) (lf 8486457120597125791768) (lf 130304812884109) (lf 130304812884109)) (node (lf 16107962577) (lf 9298240003512342544486) (lf 16107962577) (lf 16107962577)) (node (lf 70926084202605) (lf 8781587002582412951560) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319140) (lf 8855464061865049227292) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861204) (lf 16577331248) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549845) (lf 9445579719443640451084) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 9298194933431208296488) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838161) (lf 1071955128611618852) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345000124) (lf 140750105870396) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745419427) (lf 136354877866086) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 9298167921729048674362) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621361844068073512) (lf 7674476113383164837896) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3318163) (lf 936838887815544864) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3342667) (lf 7674737350748855124028) (lf 1122439)) (node (lf 16040583343) (lf 8855473066865280729112) (lf 16040583343) (lf 16040583343)) (node (lf 134155184283858) (lf 806241099449761800) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926083956785) (lf 103363488743436) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101165338640520) (lf 1080987063388209219) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023591) (lf 9297933724652820332584) (lf 2023591) (lf 2023591)) (node (lf 1008927827197329564) (lf 15972810803) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140754200477940) (lf 8707863078881247084556) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 35736342732825) (lf 136350985551916) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 8265006130714777223212) (lf 106115557138605) (lf 106115557138605)) (node (lf 106993846205060452603936802) (lf 1153024870713393212) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9445881521099734106302) (lf 130856782774366) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101716705222821) (lf 8855139800492854706200) (lf 101716705222821) (lf 101716705222821)) (node (lf 15302459524) (lf 9150666030031676768320) (lf 15302459524) (lf 15302459524)) (node (lf 68726792478765) (lf 130851011411976) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162395) (lf 1153024867290284064) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261111943) (lf 3244381) (lf 9445669823322025230406) (lf 110512261111943)) (node (lf 106114751783085) (lf 6641602571436743295004) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967255) (lf 1153019920025387016) (lf 8120967255) (lf 8120967255)) (node (lf 1007733) (lf 8781343810401557757964) (lf 1007733) (lf 1007733))) (node (node (lf 102814874558611) (lf 136349643374616) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 8265006128515753967656) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 135801497583648) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16846250171) (lf 11006148640) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528357437477) (lf 117660629778496) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 9150593961442522431532) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 999913478498795600) (lf 15369789605) (lf 15369789605)) (node (lf 70926889590849) (lf 8117306067439661121562) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1342130966965354530) (lf 900814493674995736) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027399367) (lf 1135033563357347942) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091565) (lf 936823494652723208) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227941) (lf 1062971565098647584) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3408183) (lf 9445624768634053771300) (lf 286727)) (node (lf 59927477723173) (lf 8486367048604578218008) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 7305757404690416893960) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1294470) (lf 3162479) (lf 8707863122861712195676) (lf 1294470)) (node (lf 1466531) (lf 900825489059872796) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 1071955127001006092) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 9445471633052583362572) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569869) (lf 123155906297886) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 9150548923247225389096) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338129) (lf 846775147242684452) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719085) (lf 114361021104176) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229436549) (lf 136353804124246) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 7896071253637961613364) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121016421) (lf 1153057309192093790) (lf 8121016421) (lf 8121016421)) (node (lf 141304224555201) (lf 8707800036183045177370) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8707755012281399296048) (lf 2483134469)) (node (lf 1062952877965025420) (lf 8265105198911463276568) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698586323) (lf 9372081028500401651824) (lf 14698586323) (lf 14698586323)) (node (lf 7584211025) (lf 8781641045777941495816) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671546515) (lf 3375485) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 9150666010240467468316) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441811996) (lf 13289021510) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443416757) (lf 8707754992490189996044) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671579287) (lf 138549740404776) (lf 10671579287) (lf 10671579287)) (node (lf 68723570810909) (lf 9298275998224501112872) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212113) (lf 936845484885434416) (lf 123710025212113) (lf 123710025212113)) (node (lf 2089087) (lf 129755660517446) (lf 2089087) (lf 2089087))) (node (node (lf 15503515783) (lf 138555109113976) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151800) (lf 7896161332227578953792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742819) (lf 8781280757807751200776) (lf 7315742819) (lf 7315742819)) (node (lf 3178761) (lf 1071946878649925664) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3244369) (lf 8781541995173441486908) (lf 1237127)) (node (lf 35737416622121) (lf 9372026936926361485336) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839052823) (lf 1112497968739041288) (lf 5839052823) (lf 5839052823)) (node (lf 141303419363537) (lf 122055186694156) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101165338640520) (lf 94568200896536) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543157) (lf 9371729708147047514152) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 17181335680) (lf 1826911) (lf 1826911)) (node (lf 140754200477880) (lf 9445795892225754628108) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10625756950164884652056) (lf 131953073193006) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472877) (lf 9150449846254446313516) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772475619) (lf 936857582130823238) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 140753461313646) (lf 2105473) (lf 2105473))) (node (node (lf 6789194545579406164104) (lf 8855148807692109463576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 56630687948871) (lf 9372062987713613070400) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144620) (lf 6493947543058389352456) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293467) (lf 1062958370958917664) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812293645844612) (lf 3162463) (lf 9445723866517553774662) (lf 900812293645844612)) (node (lf 132504104607919) (lf 7822194192156302082076) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510256153) (lf 98415686189068) (lf 6510256153) (lf 6510256153)) (node (lf 2007267) (lf 846753699786391564) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 94568469331996) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 9298023796645367906344) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 108863664209952) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 13959299104) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274378863047984037892) (lf 136352327729216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 8855464070661142249516) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 1071971067906097203) (lf 16443547813) (lf 16443547813)) (node (lf 70926621089857) (lf 9445471640749164757018) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 4094042157) (lf 8412490000317058220056) (lf 4094042157) (lf 4094042157)) (node (lf 647235) (lf 8265105231896812109908) (lf 647235) (lf 647235)) (node (lf 1135039063399415980) (lf 1071931485487104008) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3195179) (lf 1153051255569743904) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 8781587017975575740452) (lf 548899)) (node (lf 97318390243469) (lf 963880281621315608) (lf 97318390243469) (lf 97318390243469)) (node (lf 184725470322766) (lf 9298276029010826690656) (lf 184725470322766) (lf 184725470322766)) (node (lf 140203773452463) (lf 7674737322161552801800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 3309935) (lf 9445804943405474496604) (lf 1204243)) (node (lf 11363716799950966136882) (lf 9298023790048298139676) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 417824) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 8191147079233580695564) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 95668786282536) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 9298167911833444024360) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 936847139790258212) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224653501) (lf 130853695766576) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526037914533249156) (lf 131956428636256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 9298167918430513791028) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121016361) (lf 1153057310265835630) (lf 8121016361) (lf 8121016361)) (node (lf 141303419248833) (lf 8781641055673546145818) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 8707800048277673082928) (lf 11074117765)) (node (lf 3288719399) (lf 8486511163792654336024) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1112466082901360648) (lf 14698569875) (lf 14698569875)) (node (lf 8657969261) (lf 9445732839631948070920) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429642887) (lf 3383707) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 7084324435803647606824) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 13959618640) (lf 139103053766869) (lf 139103053766869)) (node (lf 974935) (lf 8191291194421656813580) (lf 974935) (lf 974935))) (node (node (lf 14966841503) (lf 102266124582956) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187757) (lf 8855220876281263800364) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564942032) (lf 990888683031461936) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711701987074490430) (lf 122059750096976) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 26940786647049) (lf 6198808653873847435288) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 9150548936441364922432) (lf 581699) (lf 581699)) (node (lf 876643) (lf 90169080578056) (lf 876643) (lf 876643)) (node (lf 3293449) (lf 990888681219162144) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 9445723861019995635772) (lf 13356032135)) (node (lf 62125695672361) (lf 6346436651858344083484) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951430) (lf 1112510063367127048) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419347121) (lf 693631310576697356) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 32437673615379) (lf 105563317338136) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362543145) (lf 9297969753449839362088) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 1112497969947000858) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 96767358402586) (lf 8523833403) (lf 8523833403))) (node (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 7896161321232462676012) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 1112511167039520838) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 999883785980084250) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 828759099802173576) (lf 7895963151853741735960) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027736550504384708614) (lf 1144031966519083094) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873125) (lf 8117261021547782684680) (lf 132507057873125) (lf 132507057873125)) (node (lf 3178785) (lf 999913472794427424) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155085) (lf 3318163) (lf 9445795924111591833670) (lf 1155085)) (node (lf 132504104607913) (lf 9297933718055750565916) (lf 132504104607913) (lf 132504104607913)) (node (lf 1549304248956272664) (lf 1112485874379390988) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023651) (lf 999876089398689804) (lf 2023651) (lf 2023651))) (node (node (lf 981886983818403986) (lf 13423050780) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341787) (lf 1035937876733116456) (lf 4228341787) (lf 4228341787)) (node (lf 140202699612319) (lf 120958292295712) (lf 140202699612319) (lf 140202699612319)) (node (lf 68726792364093) (lf 15972810784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99517145063587) (lf 15302459492) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 9150620983040286703660) (lf 12953575611) (lf 12953575611)) (node (lf 7449927751) (lf 1153035865829670992) (lf 7449927751) (lf 7449927751)) (node (lf 141304359002361) (lf 8191147086930162090010) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3020201997) (lf 9371720692151699734552) (lf 3020201997) (lf 3020201997)) (node (lf 876611) (lf 9150593983432754987092) (lf 876611) (lf 876611)) (node (lf 69826572574827) (lf 7305649318299359805448) (lf 69826572574827) (lf 69826572574827)) (node (lf 3326251) (lf 8117360116132747804708) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 8781641061171104284708) (lf 1335429)) (node (lf 130304007577741) (lf 1117002668952191000) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 9150621013826612281444) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788341934) (lf 8781541966586139164680) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 945853788618670227) (lf 3391859) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702859460773) (lf 1135017067730141212) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 11006271524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114405) (lf 7305757406889440149516) (lf 16712114405) (lf 16712114405))) (node (node (lf 120958896808090) (lf 13423149096) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221977645) (lf 9150611973642008690728) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321697) (lf 1112510065246175268) (lf 6510321697) (lf 6510321697)) (node (lf 139104664395965) (lf 120958896275516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6912548903) (lf 126459138850916) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744829) (lf 8265006138411358617658) (lf 141300197744829) (lf 141300197744829)) (node (lf 8121098281) (lf 6051162634893771505672) (lf 8121098281) (lf 8121098281)) (node (lf 9482770506746634698944) (lf 9445795899922336022554) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1543577607) (lf 3195211) (lf 8781641067768174051376) (lf 1543577607)) (node (lf 11879702695) (lf 9371954879332323426328) (lf 11879702695) (lf 11879702695)) (node (lf 7852499029) (lf 98415417753608) (lf 7852499029) (lf 7852499029)) (node (lf 62129722499121) (lf 84671790792716) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910025) (lf 3211649) (lf 1677910025) (lf 1677910025)) (node (lf 1564839) (lf 8412490009113151242280) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 16577708126) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 8191345237617185357836) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793629) (lf 123156845821996) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665309) (lf 9297969755648862617644) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589668560) (lf 891816092325429308) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358887615) (lf 129757136912476) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825541129) (lf 7822122132363240767512) (lf 3825541129) (lf 3825541129)) (node (lf 14295834757) (lf 9298167925027583557696) (lf 14295834757) (lf 14295834757)) (node (lf 16040943843) (lf 114358336749576) (lf 16040943843) (lf 16040943843)) (node (lf 3244301) (lf 891816085010481184) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188972292462395396) (lf 3342681) (lf 8117504250012521594950) (lf 1188972292462395396)) (node (lf 11216124826914795126824) (lf 8412471988117571960860) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798001593970114710) (lf 1071931485487259656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731837104) (lf 7674539165976971395084) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10404369013426366930962) (lf 123155503644696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622761) (lf 9297996775047603634216) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 1062947928685772826) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980598971) (lf 120956614574106) (lf 16980598971) (lf 16980598971))) (node (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697948) (lf 8265105209906579554348) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315693605) (lf 1071965574978715718) (lf 7315693605) (lf 7315693605)) (node (lf 70927023743073) (lf 6493992588950267789338) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 7181131823) (lf 8855193843688383250456) (lf 7181131823) (lf 7181131823)) (node (lf 117661167575174) (lf 1080989268317175908) (lf 117661167575174) (lf 117661167575174)) (node (lf 130307900350637) (lf 738665108095631368) (lf 130307900350637) (lf 130307900350637)) (node (lf 3293473) (lf 999920069864292384) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1206988891270258692) (lf 3211625) (lf 8781641085360360095824) (lf 1206988891270258692)) (node (lf 1080969475564880044) (lf 7084360458003596869660) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6241869907) (lf 1112497969007476748) (lf 6241869907) (lf 6241869907)) (node (lf 2056403) (lf 6493992581253686394892) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 125354795368476) (lf 33537319477275) (lf 33537319477275)) (node (lf 855787295844221082) (lf 7896161319033439420456) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621479582) (lf 129754385448992) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 114852675792889672121417788) (lf 108862657576996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125906229436579) (lf 17047289982) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 9298276000423524368428) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 999920071542030428) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304358969585) (lf 8781496940485470027802) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 7315234829) (lf 8486313005409049673752) (lf 7315234829) (lf 7315234829)) (node (lf 1917146) (lf 9371954913417183887446) (lf 1917146) (lf 1917146)) (node (lf 110621361578709332567834702) (lf 8707601867903835865096) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3211569) (lf 7305757420083579682852) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 8117459195324550135844) (lf 286725)) (node (lf 59927477755949) (lf 9371783742546483036184) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731143) (lf 9150666042126304673878) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 8117360100739585015816) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11544002701) (lf 3260781) (lf 8781713142954398154832) (lf 11544002701)) (node (lf 417827) (lf 900822190524940316) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 1112511163147206668) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 8191093036038052151308) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477261) (lf 139648446742556) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 8265105207707556298792) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 140754065293344) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180253) (lf 130852890460196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905424130181) (lf 123159664394326) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 900822192135553076) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 1112518865231642718) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304224751841) (lf 9445624763136495632410) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7674737344151785357360) (lf 1089541)) (node (lf 846773498580074636) (lf 8855392002071987912728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839167571) (lf 9372026979807314968678) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 9445669789237164769288) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319574692) (lf 9150611967044938924060) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839366271999406669852) (lf 12616958003) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549813) (lf 7674737324360576057356) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454295) (lf 126455112319016) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723839311901) (lf 9371981909726180720680) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 1153019921904435236) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513899808129212) (lf 114362497499206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15503515811) (lf 136355548954736) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 8855473085556978401338) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361844068057128) (lf 8117197971152999383048) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3350935) (lf 990882084149297184) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 8117459208518689669180) (lf 10134560903)) (node (lf 1071961176731410598) (lf 9150620972045170425880) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 846775145363636232) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 108861046964236) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268885128) (lf 1144037459110920259) (lf 10268885128) (lf 10268885128)) (node (lf 2023575) (lf 9371720700947792756776) (lf 2023575) (lf 2023575)) (node (lf 1135030266232520860) (lf 15973376110) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153058410315284664) (lf 8781650055176219508748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293661) (lf 138550008840236) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138589) (lf 8412580083304722071596) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 1153057306910392380) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 140752387571806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121808009) (lf 9150287705672744402968) (lf 97318121808009) (lf 97318121808009)) (node (lf 125358554284164) (lf 9298239982621621616704) (lf 125358554284164) (lf 125358554284164)) (node (lf 68727060930661) (lf 140746616209416) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195163) (lf 936857579513495584) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261243017) (lf 3277149) (lf 8191345269503022563398) (lf 110512261243017)) (node (lf 132503030849709) (lf 6862963500321660567580) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510272537) (lf 1153057303420731400) (lf 6510272537) (lf 6510272537)) (node (lf 111830139851395718072385586) (lf 9445426597056309575692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 8412580081105698816040) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 103358119960608) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846119099) (lf 11811553312) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894308389) (lf 123158187999296) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 9298167914032467279916) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 1112511167710609488) (lf 16443613413) (lf 16443613413)) (node (lf 70926889525313) (lf 8191093043734633545754) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1342130966965370914) (lf 7822194189957278826520) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512009) (lf 1117024662405972080) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 990866690986475528) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309861) (lf 1071978764487606304) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 8117504231320823922724) (lf 548871)) (node (lf 59926403915789) (lf 8855301930079440338968) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192783) (lf 9298194964217533874272) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485287) (lf 8117414143935113560072) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1425542) (lf 3211631) (lf 8781650099156684619868) (lf 1425542)) (node (lf 1466515) (lf 8265006121918684200988) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 1112519959240359948) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 7305703363693911605260) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020239958042) (lf 131951999451166) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311931) (lf 8486511172588747358248) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838175) (lf 891811143516471332) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719069) (lf 120958090969136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6641602578041397330052) (lf 139652339056726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567457) (lf 8265006135112823734324) (lf 70922862567457) (lf 70922862567457)) (node (lf 6913040425) (lf 1071986465699643500) (lf 6913040425) (lf 6913040425)) (node (lf 141303956250849) (lf 8781587012478017601562) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 8781541988576371720240) (lf 9463472261)) (node (lf 1062952877763625100) (lf 8486466127796380549144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 630578718045208584) (lf 14295916691) (lf 14295916691)) (node (lf 7584210993) (lf 9445723832432693313544) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429642899) (lf 3416479) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 8265006123018195828766) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 16577511494) (lf 123709890978005) (lf 123709890978005)) (node (lf 991351) (lf 8781541968785162420236) (lf 991351) (lf 991351))) (node (node (lf 12819095707) (lf 139649252048936) (lf 12819095707) (lf 12819095707)) (node (lf 68723570745373) (lf 9372062974519473537064) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345490653) (lf 936847140595564592) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 130855172161606) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8486285992611741450374) (lf 139654620758136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151792) (lf 8855392024062220468288) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8255283307) (lf 9445363544462503018504) (lf 8255283307) (lf 8255283307)) (node (lf 3211529) (lf 1153011673150554144) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3260753) (lf 9445624781828193304636) (lf 1368199)) (node (lf 62125695688745) (lf 9372080980121890029592) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 936847137911209992) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363505) (lf 129751768203276) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12349284488) (lf 95667712540696) (lf 12349284488) (lf 12349284488)) (node (lf 3825639465) (lf 6862999535715749363752) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701915) (lf 17181892736) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849851) (lf 9445804899425009385484) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516225564) (lf 102266661453876) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 9298023798844391161900) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504007331) (lf 1112503470458011718) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 891797393312579610) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 828759099802173604) (lf 6346436649659320827928) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12027736550504854511682) (lf 1008923977697722454) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314407980) (lf 6936669400828223897608) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326235) (lf 1071965570347876384) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7379454317793297612932) (lf 3211615) (lf 8707863110767084290118) (lf 7379454317793297612932)) (node (lf 106114751766697) (lf 7895981168451274506268) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120868889) (lf 135799081533452) (lf 8120868889) (lf 8120868889)) (node (lf 2007251) (lf 891789696731185164) (lf 2007251) (lf 2007251))) (node (node (lf 837756402579759250) (lf 98966515908636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9150449853405299277976) (lf 9371810772940340330536) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 135802974158880) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492541) (lf 14764703776) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88255274414894044026257412) (lf 138551351017536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 9150611975841031946284) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 1071971072536854608) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926620958785) (lf 7305703371390492999706) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 3288702989) (lf 8855211858086892765208) (lf 3288702989) (lf 3288702989)) (node (lf 745551) (lf 8412679184486756958292) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 1152996279987732488) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244331) (lf 1153052355081388064) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9445669804630327558180) (lf 9518817198302440767492)) (node (lf 130304007577765) (lf 1008916277895102488) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756686) (lf 9372063005305799114848) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1144046262788374758) (lf 8117459179931387346952) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10403111059) (lf 3342703) (lf 8781713150650979549278) (lf 10403111059)) (node (lf 11363716797751741530148) (lf 1035937875927810076) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070875) (lf 1466400) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 8707655913298387664908) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719730829) (lf 98967321215016) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 9371954888128416448552) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329633) (lf 936838890433151012) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224522429) (lf 140749300564016) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113556504708) (lf 136354475212896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 8855473082258443518004) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121098341) (lf 76974940848136) (lf 8121098341) (lf 8121098341)) (node (lf 9482770506747171700960) (lf 9445723842328297963546) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1155205) (lf 3293511) (lf 8781587024572645507120) (lf 1155205)) (node (lf 4228259887) (lf 8855446045267516456984) (lf 4228259887) (lf 4228259887)) (node (lf 981902380739747986) (lf 12013600776) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7584194641) (lf 8781713103371979554824) (lf 7584194641) (lf 7584194641))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 900814494748737576) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 16577593424) (lf 121510733455517) (lf 121510733455517)) (node (lf 2040055) (lf 8707800028486463782924) (lf 2040055) (lf 2040055))) (node (node (lf 999903581552459926) (lf 105564659515436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187741) (lf 9150368781461153497132) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095056) (lf 1062947930162167856) (lf 123709958095056) (lf 123709958095056)) (node (lf 141304358985967) (lf 129756331606096) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3288670245) (lf 6346382606463792283672) (lf 3288670245) (lf 3288670245)) (node (lf 680003) (lf 9298122889031309770816) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 96766150443016) (lf 16040960235) (lf 16040960235)) (node (lf 3326217) (lf 999895880608120864) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3375445) (lf 8781713131959281877052) (lf 1122313)) (node (lf 62126769446957) (lf 6420223628153316507676) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 999897532694511624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057660081) (lf 6493947545257412608012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404224882845128286226) (lf 13423018008) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543129) (lf 7084387486198430908456) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451359) (lf 936847139119169562) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114833147) (lf 103364428267546) (lf 17114833147) (lf 17114833147))) (node (node (lf 303139) (lf 138550545711156) (lf 303139) (lf 303139)) (node (lf 139100905906333) (lf 8265096202707324796972) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693667) (lf 1062958375723958342) (lf 7315693667) (lf 7315693667)) (node (lf 70927023808625) (lf 1062934181702795290) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 828759099802157192) (lf 8264898033328603856920) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 127008023060679) (lf 1080987069293920352) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091627) (lf 8191047997842755108872) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211553) (lf 1062963868517138464) (lf 3211553) (lf 3211553)))) (node (node (node (lf 147336437276676) (lf 3514795) (lf 9445804931310846591046) (lf 147336437276676)) (node (lf 864788446912544936) (lf 7084333436405832597532) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549304248956256280) (lf 846775145632071692) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2023635) (lf 1062926485121400844) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952621714) (lf 116558702215196) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8254873627) (lf 1080973873006903336) (lf 8254873627) (lf 8254873627)) (node (lf 140202699579551) (lf 135804450734112) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419804) (lf 17180917792) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125905424130211) (lf 15436677222) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575599) (lf 9371981911925203976236) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 1153057308252569680) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002353) (lf 8707655920994969059354) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7315234853) (lf 7822203197156533583896) (lf 7315234853) (lf 7315234853)) (node (lf 876635) (lf 9150611997831264501844) (lf 876635) (lf 876635)) (node (lf 69826572574823) (lf 7674584199774221926408) (lf 69826572574823) (lf 69826572574823)) (node (lf 3440943) (lf 8191147092427720228900) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 8707863092075386617892) (lf 1204359)) (node (lf 103915460010125) (lf 1144024266716463128) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430984) (lf 9150666049822886068324) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144045712696983726) (lf 9445624753240890982408) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 8486511165991677591580) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1810525) (lf 12013830180) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 8117414146134136815628) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282651873420) (lf 116559507521576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977629) (lf 9371972902526925963304) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 999897534573559844) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104127525053) (lf 122058407919676) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745435815) (lf 131956697071716) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 8855301948771138011194) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621361844068073572) (lf 6493884492663606050824) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 9482770504547611443392) (lf 792723697592205344) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 8707863098672456384560) (lf 2617319431)) (node (lf 12819243183) (lf 8486529178191163850776) (lf 12819243183) (lf 12819243183)) (node (lf 1531287651155091538) (lf 806234502379896840) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8657969233) (lf 9395503116) (lf 8657969233) (lf 8657969233))) (node (node (lf 31338296188937) (lf 15033172035) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564823) (lf 8486276985408123666472) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 15839158380) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 8707854071681992327180) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749209) (lf 125355869110316) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 7084387488397454164012) (lf 103916399599773) (lf 103916399599773)) (node (lf 140752589652176) (lf 1112497972228702268) (lf 140752589652176) (lf 140752589652176)) (node (lf 140204578824415) (lf 130856648556636) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318121824421) (lf 7895909108658213191704) (lf 97318121824421) (lf 97318121824421)) (node (lf 15369576581) (lf 9371954901322555981888) (lf 15369576581) (lf 15369576581)) (node (lf 16846282987) (lf 120955406614536) (lf 16846282987) (lf 16846282987)) (node (lf 3260685) (lf 990895278289027104) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740061028098481635332) (lf 3490139) (lf 8191291226307494019142) (lf 9740061028098481635332)) (node (lf 11216124835161333678124) (lf 8486258964412544385052) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272597) (lf 1071955126732570632) (lf 6510272597) (lf 6510272597)) (node (lf 1085498367919390896) (lf 8117261023746805940236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87421711769747) (lf 125354526933016) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 9371783751342576058408) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 1071955127940530202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816747) (lf 122056126218266) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235080355) (lf 138550948364346) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808194401632412) (lf 9150548925446248644652) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852564517) (lf 1071965570952183878) (lf 7852564517) (lf 7852564517)) (node (lf 70927023743041) (lf 6936714446720102334490) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1342104577880981538) (lf 9150341748868272947224) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 126457260597382) (lf 1117018065336205412) (lf 126457260597382) (lf 126457260597382)) (node (lf 139104127639725) (lf 792708304429383688) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326241) (lf 1062970465587003424) (lf 3326241) (lf 3326241)))) (node (node (node (lf 95118293049477) (lf 3228009) (lf 9445723872015111913552) (lf 95118293049477)) (node (lf 1080969475564880040) (lf 900818891990007836) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8255152219) (lf 936847138179645452) (lf 8255152219) (lf 8255152219)) (node (lf 2056371) (lf 6936714439023520940044) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 126454307012636) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126004373065261234) (lf 8265096200508301541416) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144037465621446814) (lf 135805524607008) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 114852675792886373586534460) (lf 114360215797796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 9372062976718496792620) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 1071977669606621276) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969569) (lf 7674737332057157451802) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 33538393350181) (lf 8855247886883911794712) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465223) (lf 8855464093750886432854) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 8781388844198808289288) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3244337) (lf 8117414159328276348964) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 8191246171619522560036) (lf 548869)) (node (lf 59926672416781) (lf 7896071238244798824472) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 9372026971011221946454) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 8707655911099364409352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 94568470126724) (lf 3309933) (lf 9445795929609149972560) (lf 94568470126724)) (node (lf 1482931) (lf 8264979100320919928860) (lf 1482931) (lf 1482931)) (node (lf 104576584825608357357961242) (lf 1062947927746248716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007157) (lf 8707601870102859120652) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521677) (lf 105563719991326) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026805) (lf 8486466136592473571368) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 806241101328810020) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067180221) (lf 103365904662576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413499013) (lf 126458199326806) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 8264979113515059462196) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1071978769118249054) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686305) (lf 8117504225823265783834) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 872488965) (lf 3440961) (lf 8117459201921619902512) (lf 872488965)) (node (lf 1062952877965025444) (lf 9150539907251877609496) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 102157552558725185994768402) (lf 9298276037806919712880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946225) (lf 8191345235418162102280) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893319) (lf 3187075) (lf 10268893319) (lf 10268893319)) (node (lf 516153) (lf 8855473069064303984668) (lf 516153) (lf 516153)) (node (lf 12839492374438441861148) (lf 12617932860) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547861) (lf 8117459182130410602508) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165851) (lf 131952670539816) (lf 52229017165851) (lf 52229017165851)) (node (lf 33538661785629) (lf 9150666016837537234984) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838113) (lf 846775148047990832) (lf 8657838113) (lf 8657838113)) (node (lf 9335178535360133824700) (lf 120959567364166) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745419399) (lf 138554572243056) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 9150620990736868098106) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925227) (lf 8190984947447971807240) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 999889283538255904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3178833) (lf 8191246184813662093372) (lf 11208302727)) (node (lf 1450033) (lf 9150666008041444212760) (lf 1450033) (lf 1450033)) (node (lf 5839151175) (lf 1112492471180820488) (lf 5839151175) (lf 5839151175)) (node (lf 132507192107217) (lf 114358605185036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12349284502) (lf 85772107743256) (lf 12349284502) (lf 12349284502)) (node (lf 9076653869361316282518) (lf 9150368779262130241576) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135028616763703452) (lf 15972884590) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315284664) (lf 9445732841830971326476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293657) (lf 139649520484396) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 8486367059599694495788) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 936857579513495603) (lf 15772459235) (lf 15772459235)) (node (lf 9445881518900173848766) (lf 130857722298476) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716168319113) (lf 9297861658262689251352) (lf 101716168319113) (lf 101716168319113)) (node (lf 15302557828) (lf 9372026958916594040896) (lf 15302557828) (lf 15302557828)) (node (lf 62129722662957) (lf 693629111553441800) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244315) (lf 990900775847247904) (lf 3244315) (lf 3244315)))) (node (node (node (lf 756688309476966532) (lf 3293533) (lf 8707854103567829532742) (lf 756688309476966532)) (node (lf 106114751783081) (lf 7084324429206577840156) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885273) (lf 12013633548) (lf 8120885273) (lf 8120885273)) (node (lf 2023669) (lf 738667307118886924) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 139648178307096) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 8855301938875533361192) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 103362079457312) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 12616957984) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 126456722931776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 1062963873282097232) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889394241) (lf 8707601877799440515098) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1417261) (lf 7895981166252251250712) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 1135043458961997944) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399416036) (lf 999873890375434248) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326245) (lf 1153043558988234784) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 8191291207615796346916) (lf 286739)) (node (lf 59927477723149) (lf 9150449835259330035736) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271053890756686) (lf 9150666047623862812768) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 131407411994799) (lf 8781496930589865377800) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1425566) (lf 3244399) (lf 9445732885811436437596) (lf 1425566)) (node (lf 1482805) (lf 8855301932278463594524) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 1153019920293822476) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 7674638245168773726220) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186381) (lf 139648580960286) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 8855446054063609479208) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338081) (lf 1112497970618089508) (lf 6510338081) (lf 6510338081)) (node (lf 141304224719037) (lf 122057602613296) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8412526040113757855906) (lf 125359358771296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862534689) (lf 9298023803242437673012) (lf 70922862534689) (lf 70922862534689)) (node (lf 8121098343) (lf 1153051258992459884) (lf 8121098343) (lf 8121098343)) (node (lf 141303956250817) (lf 9445669799132769419290) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 8117504237917893689392) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 8855401009271242670104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 806221308240166920) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202545) (lf 8707863076682223829000) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546503) (lf 3539325) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 6420241649148895789096) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 13959299123) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040503) (lf 9445624755439914237964) (lf 1040503) (lf 1040503))) (node (node (lf 14966579355) (lf 95669054717996) (lf 14966579355) (lf 14966579355)) (node (lf 95509714830349899919622172) (lf 9372080988917983051816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490641) (lf 936845487502917680) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457138711704186634747966) (lf 140750776959046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119024) (lf 8486466149786613104704) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 893035) (lf 84671522357256) (lf 893035) (lf 893035)) (node (lf 3227913) (lf 891809487940616224) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3293521) (lf 8707854098070271393852) (lf 1630343)) (node (lf 62126769446959) (lf 7084261378811794538524) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976631447) (lf 1112503466297262088) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507191877809) (lf 130851279847436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 7084360464600666636328) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 98416625713178) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615707) (lf 10335027226) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625756967207516225560) (lf 105565196386356) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103915996946589) (lf 9371810775139363586092) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772442787) (lf 990900781685899334) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841393) (lf 936833390257373210) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 792726454291169416) (lf 900812294651707416) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12027664488512300269574) (lf 1035945575461994582) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590572) (lf 7305604282303086018568) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375389) (lf 1153030364848504864) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652502150) (lf 3244383) (lf 9445732873716808532038) (lf 900812294652502150)) (node (lf 132503030833321) (lf 8855211860285916020764) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967193) (lf 806234502648332300) (lf 8120967193) (lf 8120967193)) (node (lf 2007219) (lf 936825693675978764) (lf 2007219) (lf 2007219))) (node (node (lf 981871590655615122) (lf 102265050841116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 1008916278968844328) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 114361222430752) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889361469) (lf 14898937888) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88255274414894044227608580) (lf 139650862661696) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 9371972904725949218860) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1071971068510322768) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 7674638252865355120666) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 7315267629) (lf 9150359763266782461976) (lf 7315267629) (lf 7315267629)) (node (lf 876623) (lf 8855401042256591503444) (lf 876623) (lf 876623)) (node (lf 1135039063399366828) (lf 6493992579054663139336) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3260715) (lf 7305703376888051138596) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 8191345250811324891172) (lf 1106053)) (node (lf 103915728511117) (lf 1035937875659374616) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513271053890756686) (lf 9372081019704308629600) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1080995317913796782) (lf 8191246156226359771144) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 3482023) (lf 9445795937305731367006) (lf 14161207443)) (node (lf 103916265447589) (lf 1080973872201596956) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 974880) (lf 14698569883) (lf 14698569883)) (node (lf 7852433461) (lf 8781442889593360089100) (lf 7852433461) (lf 7852433461))) (node (node (lf 103364630364300) (lf 102265856147496) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723570860077) (lf 8486529186987256873000) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 1112503468176310308) (lf 6510321745) (lf 6510321745)) (node (lf 139104664527069) (lf 108864268189756) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113757855876) (lf 138553498501216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288176160) (lf 9372026952319524274228) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584129065) (lf 5682227753418909384712) (lf 7584129065) (lf 7584129065)) (node (lf 9482770506747171700928) (lf 8707863086577828479002) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1351813) (lf 3342663) (lf 8191345257408394657840) (lf 1351813)) (node (lf 7449485359) (lf 9150593950447406153752) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 16577003528) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 9445795890026731372552) (lf 7584194609) (lf 7584194609))) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 7822194198753371848744) (lf 1466535) (lf 1466535)) (node (lf 139103053766813) (lf 14765416540) (lf 139103053766813) (lf 139103053766813)) (node (lf 2089207) (lf 8781587004781436207116) (lf 2089207) (lf 2089207))) (node (node (lf 18144022470681) (lf 13423181868) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472891) (lf 6862999537914772619308) (lf 139101174472891) (lf 139101174472891)) (node (lf 140752589668572) (lf 1112518862144634928) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985951) (lf 130855843250256) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2751766537) (lf 6862891440528599253016) (lf 2751766537) (lf 2751766537)) (node (lf 811075) (lf 8855446067257749012544) (lf 811075) (lf 811075)) (node (lf 15906726115) (lf 103363220307976) (lf 15906726115) (lf 15906726115)) (node (lf 3178765) (lf 1062946276330831904) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061028098481635332) (lf 3227993) (lf 9445795918614033694780) (lf 9740061028098481635332)) (node (lf 62126769446953) (lf 7084306414808068325404) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 1112511162878771208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419117745) (lf 6936669403027247153164) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404368998033204142098) (lf 116558433779736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 900822191330246696) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 936833392875012122) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 108861986488346) (lf 16980599019) (lf 16980599019))) (node (node (lf 811043) (lf 105565599039546) (lf 811043) (lf 811043)) (node (lf 7084401006900703232156) (lf 8855392013067104190508) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806309) (lf 1112518863621029958) (lf 6778806309) (lf 6778806309)) (node (lf 70927023808609) (lf 1071941381091754010) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3959808045) (lf 8412471985918548705304) (lf 3959808045) (lf 3959808045)) (node (lf 127008023044231) (lf 1117015866312949856) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057873069) (lf 8707556831907562078216) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244321) (lf 1071971067906097184) (lf 3244321) (lf 3244321)))) (node (node (node (lf 147337511018500) (lf 3195235) (lf 8191345275000580702288) (lf 147337511018500)) (node (lf 8855301943827497320616) (lf 8855220867485170778140) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1794139) (lf 1112492471449255948) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 1071933684510359564) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 1117002670025932840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621479638) (lf 122057803939872) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852675792889672658419772) (lf 96768029491236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99517413499043) (lf 16107765872) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575583) (lf 9150666019036560490540) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563297027211302) (lf 999920069864292403) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304359002337) (lf 8781442897289941483546) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 4094009357) (lf 7084360455804573614104) (lf 4094009357) (lf 4094009357)) (node (lf 1486246157188972610) (lf 8486511197877514797142) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574767) (lf 8117306057544056471560) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457327) (lf 8707655926492527198244) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3309885) (lf 8781650068370359042084) (lf 1335431)) (node (lf 130304812884133) (lf 7896161310237346398232) (lf 130304812884133) (lf 130304812884133)) (node (lf 15034097864) (lf 9372026978707803340900) (lf 15034097864) (lf 15034097864)) (node (lf 1974385) (lf 8117504215927661133832) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 3506547) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 8855446047466539712540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718605909) (lf 16577232932) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114357) (lf 8707709956493916209164) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282651873420) (lf 117659019165736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 8855473075661373751336) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 1112511164757819428) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131228) (lf 129754989428796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11342766215) (lf 136354743648356) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 9298023806540972556346) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621357445350457384) (lf 6936606350433440595976) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 9482761497348356702400) (lf 846766893925957664) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 8781650074967428808752) (lf 4764803079)) (node (lf 16040468655) (lf 8855464059666025971736) (lf 16040468655) (lf 16040468655)) (node (lf 14832804051) (lf 738665113665699848) (lf 14832804051) (lf 14832804051)) (node (lf 8657969201) (lf 90169349013516) (lf 8657969201) (lf 8657969201))) (node (node (lf 2214797321) (lf 774702703288090648) (lf 2214797321) (lf 2214797321)) (node (lf 2023615) (lf 8855211866882985787432) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 15838666860) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056889) (lf 8781641047976964751372) (lf 1056889) (lf 1056889))) (node (node (lf 53328528793625) (lf 126455380754476) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021037) (lf 8855274919476792344620) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 990895284127760444) (lf 1859683) (lf 1859683)) (node (lf 140203773386943) (lf 140752253354076) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 92919941079177) (lf 8264843990133075312664) (lf 92919941079177) (lf 92919941079177)) (node (lf 15302557896) (lf 8855473088855513284672) (lf 15302557896) (lf 15302557896)) (node (lf 1126030764565946594) (lf 122054918258696) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293453) (lf 1062952873400696864) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972293469052934) (lf 3178845) (lf 8707800060372300988486) (lf 1188972293469052934)) (node (lf 11216124835161333661736) (lf 8855193845887406506012) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120885333) (lf 1071931486091722760) (lf 8120885333) (lf 8120885333)) (node (lf 1153054011731607728) (lf 8191048000041778364428) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 102815008792731) (lf 126454038577176) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 7822284270745919422504) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186910) (lf 1112519960179884058) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 17114816731) (lf 129752707727386) (lf 17114816731) (lf 17114816731))) (node (node (lf 1017911383462019235) (lf 13423345728) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298010295745849426076) (lf 8486511174787770613804) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676963) (lf 1153030368271532102) (lf 15906676963) (lf 15906676963)) (node (lf 70927023611969) (lf 7305649328194964455450) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1342130966160048162) (lf 6420241640352802766872) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1035945575462789254) (lf 1080990367828803686) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091621) (lf 846751500763136008) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178789) (lf 1071977664975962144) (lf 3178789) (lf 3178789)))) (node (node (node (lf 94568470126724) (lf 3309929) (lf 8707863116264642429008) (lf 94568470126724)) (node (lf 1080969475564863656) (lf 8855247889082935050268) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6241869851) (lf 1112503466565697548) (lf 6241869851) (lf 6241869851)) (node (lf 1859795) (lf 7305649320498383061004) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 131951865233436) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 8486457129393218813992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530088606) (lf 130853897093152) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224768237) (lf 120957285662756) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 95119098552453) (lf 123159530176596) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 1112519964609069148) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304358904001) (lf 8117459189826991996954) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 26941055082509) (lf 9371756720948718764056) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 9150611998930776129622) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 9445471630853560107016) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3309873) (lf 8707709969688055742500) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p40616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22044418885114e22a444887e91092219490884fb2427140420c521187fe3f242008fcd0e72480c7e38ced07da0fe424a8f4d020612a421b920f0122187400b804d22920f1a907c3ef0462483617881e0a41722a43fd920984ba481e118808ea40b385c70d8e1d2403122439c9200a4071224900c52d09f547fe0f581ef209147f68f68de0a3f714a420c51f98212129a8fbc3ef1e56173444188a9109247ba8fac02723ad47ce82482471d56478445487fb04ba097c11881af0122007400b801f0086386401381b300ee40243df8873103e47c407b810b01fe419c3948f80a3e30cc4147822b031947be2918418a3c347848f6c043011547ae0828078a3d320844288418a3cf12f44b651e387de41b48f19046a3cb0fbc7e58fbb23c708142e651e18f72220c1f785cd1c323aac8efc02700ed477620c91db84be47668d2884ea3af0fbc8dd51d58d761adc27f51d38d761adc27b51d185e23f028e7c2b70d0216028e6c0750f6e1ee445388a90f861eb406b800900b5472e013805aa3933f2c8dc8e6ca38f04bc7a651c58a4a3f1a3e4c8910f91470e3db91c1914e1f0c8dfc2f101b101b6018806ca37b06d487951bba35e01da8dcc6f3041e042c8dbc5cd236b42cc03c51b3a32e219a8d8c28d0516008a8d7d0b30b9946b643988870b9946ae28b85251fb543c601381b921e146a60d7825ea34f1e7c3058798a34b21cc3ff51a390a221a420883ed094946868d091a30a16145c84751a3a34241f42819082a3431434291851920ed021e00c8086a33f01ac03482e7018d467601883c2a337147c20c5199a166172a8cbc873110d465617380caa3270fe427c46058c0a0fea8c8c0ad08a9450e35b837f22851d1635b8744a31f0ba40e9518d8d9a1abc3a785f70e5d462e14382dd05410bee14482faa313192c211518782aa42c28c2c8a70f55460e73481011f65210e42183f6916701dc408c4110f9f1f04410885085f70df417d410d902222cc3e7810ca3031eec02d917f91461eba883c6b5220d1b2e35a86caa2fb22a44415147a28e0a4a8bdc3790efe0eba8bcc0a5018d45de0838f7085ef0a0c17b48b1916622c28bac2bd075d45ce4168880a2e342d43db516f816245b62148456a2d721ac4538846905320a441588ae900b22944025169916620428b3c1011b8d45960d085828d8b1ad436251638c8618e431790848d8f1ad436351578d42177c38f51058706185a403c6a122ad1f4615491050fa11e9e3d3880685270a0414951618d6e1b543a0515f8bc61c928aec6a10e450a9614382a4a2b71b543905159850e0b6415051578bbe1c828aac14b22a71ee48a8c8a90fa9453e76a81011e3545363528722a29707ec77848998d6a1a7c16f86c48f531ea444c8664a29315142c15147904a45164568802a2871b843a248098f5220241545141835218242c2513f820e3b3a89ec67d058d44ee35482a2a273040407c8eeca14f0a24853429f850e0a7a151c287054544de0f981f51d29429e37090a6a26b3fdc0fd8e7aa26707ec2d785cca2631b543a1512d85ce44b2897c9ef08d22792896c0a9019106b60ac81ac8e53123c077429d850e0a72392c7290cd21c92895ca57159e0c4456a512985121b6c18051278d7602a42148454a24b1ad434d8a26a2471a8439391218cf215b288fc28905f5446635a9118a23b1a8c39350bf855242fc41150fb8d6a43ea574c6b9034a15342c04adf95d22b8422f8ade876319a4066c67b0885031606682b101890eb61d882ad0759446e5768ae30eae2ba288cc2e90d3a1b2288bcbbd18221dac60a5115855a0aec0e851139786309c3a98c28a22300d4040510f85ce074a43fc2e301950e761d2839d058d1e8e3d1887ea21b0884885c0330105442617081d305760ea2883c2e50d951fd601a83c2847308e415487f5220b229440651018d6a4402881c0350105440617486caa1ff1aec30283fb085e13bc36f8455057a1d12518c21301051fde357836f0e6608e445c88970fed07560d08584839f073c15781d4944f0ba43644a219442289c518845d146d43f617586caa1f70bac3644b0ba1f22c2c588845d160543e687c8b0508be2bf287cc46308d22bea510ca1f1456117c5104a1f88c611a450f50f7835215142c050f58d361b0a879c02b03fe43c603b825b21df1ee445487faa153022c046806b00d202c41c082e7215143b645387e88f4b1e9441b43ab85b20eaa875c7bd21d3224443250e58b6a439400d815f0b0615a430a83c70bce1b7c35190e788561a12872c1a50346185a871c6a10d09438601481b700b5437e3d187f0a1bb16d41fd50db8caa108a3f2c8730fc943662488684a1af191c2da85e8a1ab22a43f550d3892a0fea858c02b216201da868c1b3219f00fc02d50cd8b6208dc0ef46c78d321b1a865c2e703994326456889aa18f1f7c416c8a7105943163f088a90f59430e31385caa18316bc2e550bf9166202285ec1c500d542ee3f488a70f6d42e63238420a16f15cc5a850ab870a1b5485550b5914e1f0a859c88710e61efa858c16b215f1eec3f1c8a30fc542b62ad85caa1571adc27687770e8942a635c81a1058d429e1bf8302830b05d40c28022a14b0b8c06350a3a14630842cb8b20a14716242c68b26a14306842c0509f8152115284ec05107c1426e1658307072505fe0b8817f0045) (q (ReplayFast.packedGroup 6 0x4bc09892570dda3f2c7c0852901f6494c3ea88a90f8a46fa92bcf2d248e3cba92ad1c907f5491e244852d0e721304921c4f722db1aec8b651c98b7a16ec34251c78912471c8e4811101de006404051c989b247fc8e486ed07163e04916808ea393491c2008f2ca38f13648e391c9246b417c379905aa39313648e3925524860fb48e48389020a47ac3df87b70f7221cc45388a90ffe1f0c3ea825d046248d40478123025e494c28f91bf1efd495675586f31d4d47261f791c91f8d494e1c4814ca4a33e1417887ef0f920362923d2011e5d48ee00b801f045606428e3d243247648d47528fc520ba47ac08283890f7e1ee443988a90ffe1f5412e8231011a010c8e38e12a46b490c1ff8fc91d520e248f581050f7e1ee443988a90ffe1f5412e8231011a023c0218123246a385a91dd24324763a947e291eb020a0e243df87b910e622a43ff87d504ba08c47e2808d011e010c09192351c2548ee92182470802491c9288fcb1d5641c41c491eb0f7222a43ea923b249e14a4091814ca4a31364376923ba48e100492184d90dce3ba491d838923d61efc3dc887311521ffc3ea825d04624884047523b89123abc756852d240248ec262524fa40249361d6924b845624d291dc12f022d48c61d6822b14cd48a61158b48a2b71224900915b09f5489e39f84faa44b0f9c20f52178c0e0fea907c7390c31483632591f7845629ba8f8c4b707f5479634c87268db71b6c17e51e3805a02028f0c51b094d471e28780bf02a146b656d830715a5461602e91850fd1413617183a6a0970bc47c2832f0fd2229c40c50478a0e129a821c3ed1102221c45388730f861efc06b800300f53e161f7920c9f0743b444048bb9e5a101c794481b845625023b8c6e105f913668fb824707de46b48e3881b208e41247dd904323fe17344418885115222443ea88bb10ca3e0c203904b1f0a41341c885150ee213640a64f8587da192c21185010a62129c822481ba38e091c40d8f8381ee3d3604080850066089a40dd1f7238e485c8d683ef07da3d341c491e1024647948f88f831152220c40d886123c6173419784071f020bbc83891f3094e419c088848f010200640794f838faa1fec0a6825d0a0208c4211808d002e020479484070a2a14247c1811120d6192c8344f839f06192c7c251f1a38e4784091921707de48a491251e58712485c1f7905d20be173444188a90faa143c0a651e19e9a0e248e39217235a0fbc1f6808b011e005c118808104ba1fec45488830fd621848f185cd241e3e0408890670a12129a7a6d1f7238e485c8d682471f8a47947e488811106221420388a7115222447e687c30fd21fec43291e1024647c47a69227075a3f3c1c588f112da0444392522787da192c21185010a62129c7e351f187da46fa8f0c3ed0116023c00b8231241e020412e8f4d02220e2c7e38fcf094e192c2808422a38f0fbc8e390491d36081c8fa91d70b9a382c00288810086229c04687e90462077a8e3d247248646b48fb83ef24760e248e3812323c247c48f185cd080e3aac83880790f7222a43ea814d23e7140428a918920e547c644388730f7e01e472251e187de417c8db8ea4a38f490c1f791e111521fec12e825f0462024400b801f0086471c0d79243048e2214443889110e620743df80791b4206cc8f88e7ea38f17348f951ad9e2e471c8d6812f1dae03ec774520b9f8a03ec7be51ada38e03dc8d691fd8116005c04051c79e2e46b41f7921723fa048c099812f238e0e2490592311f02173444188a90faa48d2905c389048e447c178895712b625743c483aca38f47f409183ed23ca489c8e351fda35a485c8fe83892415485e0f381fd040a442c804520b87de485c90585cd1aaa3e0424a808b011e007407a83fb06f61b8c17e5217811e08c412e87fb1152206c91f520ba416220a8fecfcb23ca47f41029216a49314bc21151ada35a3c5c923ce45020a3ba28d6c3ef235a412474d8207236d46b61f7924324760e248d68123248e3aac2e6888311521f543fd814904ba08c405f92411b41491e921923b07120fbc03c87bf0f7221cc45488870ffe1f542e6825d029208c405f8e192483010c04651ada48648ec1c483ef23c2490445487fb04ba08c4048801d235a3964755849501ea17341779245910a0cbc91ec891103946b692191e111521fec12e82310122010c1f78079247a1efc8d68e18a48708141018eaaa4830fbc8f088a90ff648ec1c4825d0462024402192411b4246dc70c524187de48f475585cd110a224440e923f85e20cba91ed1f523e548ee8f291b51cd948e641087c0a443048c91051f79e2e47dc91bc3ff1e5148d605f8148a46722443ec523187de3e046e785cd0086220c04688a9046248be3fd825ca45b08c4907825d24571fa445387f8a4530fb4913d1c11101488e4548860a3ef47dc8ff83ef244648962e68f2aa44704bc4428891103a3ba41c4922301f63b5a911c32f05e23b5a910c525029947de8fb8f16a43f012c22b5217910622a43fd808f046206e412d52118d76115a902c1b900b547de20091ff23ee0ffc1f783ed23da48448fe8e19240a173490b8e14a43b220c45488492437149420c5211a4220fbc8ff8f2b0b9a0e2444188a90ff648660dc825ea42f147c0849215910a43a42535211880247fc8fb83ff1f9e47947e48fcd0e72) (ReplayFast.packedGroup 6 0x4748fb523b840a091c1d687251bb247d473c838b212708ac5a64dd98dda1bcc7f04dc790f60a5491d81230a56122410283ef025e424c6ec85cd0846371c8e0c043242e02326e3cd992086371a6ecc52b09123762849c20507de0fb484985cd23ea22048e08e52a127122437386ed248e3414849523b8a56122490084fb23aa08141f791ed247636649578deca477091c1d68205212647d473c91e18716474611586051691424e37386ed1a0649aa6ecc6e7226121ee14a84d9080a21ec91d8f47080a478412391d10712424c8e8812f25663762849c4050a5e0eb4392909324c32f1420d8ba89bb30e2410283ef083e49842e688851122207419783e71bb14ad600281de9bb30bc46ec5261883e08141f39260a567081402a9261040a0fbc2e6888311521fec9588231011a005c90a51d1840a048c1f783ed1fbe04bc3798f570b9a220445387c323a203628f0c12325663fa4764812f23c14ace0918205256604bc10283ef256a1bcc2e6888710e61efc03c8e4ea56b3afc8e18f92a567048c1f78e771fbe04bc3798f572086173291dc4d9080a48ec7a352a1818e0abc122523b89b2101414a923b254214ac20f83e71b8548ee2028ef2a3c3470c7cc5131822e131243dc4d9226248ec20291ed0116023c00b82310106079c43d8fe90f5e38d2849c6ed0de6424a43dc08303ce0fbc1f692610b9a2214448886510f637ac8f08e2a90f70fbc2e6888311521fec43d92b18712097243dc3ef0b9a22144488865110622a443d83ed1fbe06e425384a9086e0f1c2a984690b4949863798fdf0f5e38aa91dc4d9080a47b4930913109b2101491d820507de0fb42e692b1110a39dc75f889110ca478291dc20523da101412383ef0de63f7c75f8e2b071201e43df8873110e1ffc2e5825d04be154c11881af0366024491d901aa2630a543bac48923aa14ac27d8423011e487c1c184c10eea44c2930cfe91d9238d41c4820324c14ac61f791b6a55f1bb48db526180f249843df52ab88521a12953c1df253f001402c5215823602028f5d2150b99335e0dc90ce852b13641fe82951e31226e44d8664852b136420183fd052a3cca40cc2f1059b0fb440c429589b20ff414a91eb253e04bc7c581eb1faa0e2483c810905e20ff416692411c4206e466b529f87fa07ac7ea91ed0f5e388291fc6ef12d9335e1f783ed04be1fec45487c50fd6200e06d800f03c50b361f7823104ba1fec86a81e0852b47ac26c929f254e0ff4097829501f604247c34295a54e04bc0918389040a0ff41f783ed255617344418885115222443ea87fb103a219419792a509520e241988697065e0ff412e825f029208c49208295247e374214ac2cd06d2066414080b903660a5440188ad10160aa41788cd6a5570e2410283ed0de63e1c95280d90f86229c3fc825d04be08c40dc92411c3d4a9e1fe92a702123cc2953c389040a0fbc9538495255617344418885115222443fd881d04ba0cbc956c23105de024400e80f4a54f47b41c4820507fa0fbc95392aba3da0ff437992a11c3d4a9e2e68883110a22a444887fb103a4a9c19752a985e23e3a953c38905e248646e852a585e23e1a951c01f03214a8610287aea53f4a3c26c529d8132025422b529b817e234a94cc0fb1cb54a5e3df87b910e622a43ff87d504ba0534904c2310246023a8f5c4d923d64a2c904929090330cbc06c90b510314a461fe8f34a4130fbc102928f07124a542e68883110a22a444887fb103a482409783fd25214a561fe86ed1e714a2607d923ea3d713641fe92891e69470e07d83ed0406470c8f5528989b24a2420183fd1e660fbc10285cd110a224440e840507fa4a3c79b9201025e4a46949838925214a4e07d8ed8a5230cbc1788ed8a51f0ff477552898dce1364944928aa51b154c2e5528b88060ff47995289880a0ff49238f36a4e31ce4938528791221ec28cfc0a5233d4a161c8928392d2106c4af5281837249fe05f805ea4fb049c93dc50f24f302fc0a55277894a49d6911884889b3136478b5273910622a442452718f361e5417283a70266090c27d83f90c31497e3e0882110a2466a92bc44508e1491e9008131248d1ebe0dc87ae91770b8c1d382bd0191136626c88bb24be3caa3d7c389017e097c3fe806191461ebc02fc0610002017a8f9c12f0239471e15e83a69177471c26c88bb1e5614c43768f2e9177471c92b84d9048e108c45d906d080e41c43258fcb075a0e248f98964a4df1ebc45187fca4d749ac260526d888210fc8e448bb8dda3cbc211864b117549ae2209269887e49528b7c73909ee1aec8b752678f361e5417283a6a4cb13dc35d92638162115a92bcf2b238e14ac24484d90dce130420f921f0262108c12386ed24ae17c47748389087e0f9c062865b1b7232b422b80bf09ee1dfc469525b833a091290fd1d509f2022c214921ea45b0a2417e51c7a38e3c928ffc9c310fe2a3a8f4c7c3114e1f4a8e3c4d907fe471c8f490650de641b28f4c4d9238e47fc92d8123025e47a47e590671f020e2428f8109245a494c92087db1c32498643987ff243147a63798fc71efe03ec29291e8a4b713648e391ed24be3f2c8338e190712147c08480bf24b6466a92fc6f31e4d471e8e39236a4bb010c016806aa3d3494c8f487dca4b70544428925990421f728e3c40109b21b9c1f691c70246))) (q (ReplayFast.packedGroup 6 0x10841f382471c4e241e05f8969117623823f4c7db048e1fa41d68725071246fc43dc3892386423a3f4c423040a192c3f4908c8fff1cec12186188fd3146c8e847db9fb63f947f1820523a21404211864b0a323f9a3bac4d908060bf43ba80f7048e3d343ed81051c951f6e26c840305fa3bba3bac2fd052a13643ba8403080a091c29883ad0ffe1fa47a684b1120e14042018eef1f2a46e40919217248221ec43987db24a51fa620182470a620eb43f489079f363f8a3f4c403048e14c41d68f9b040a0fbc7398fe70dda17348fa8881110e379c453887300861fa43df808d00f608c495a47ff9f363f923bac4d90806101414a82fd1e86091c3ba8f4d0222108c32583ad0ffe100c1238eef0712241c920808d1b7e01340258135055a074c4b3c1b91231241e2018eef0712090c30481350162259c1e589628fff091c211864b075a3d340888403011e022c11882430c0e182400b911f07f6020c24584b703ce1ffc7f18f97071246a23ffc4030ffe0e24201890712ca259c4b6813f07961bb446989631b16427a3ffcf531fce0e2c376904a8eeb136414a82fd0eea3d448ad838908063b0c7ab820300f2010c3df808d10e608c43ff825ca2b70e2420184051e86091c102915b048e192c1d682050712492a43dc20507120fbc44387ff0b9a1bb443d515ba2b604b4914822b074e2d8417282e316ee11bc4f6515ba4520ddc1d382b102693d4626c829505fa1dd48f68f511eaf100c7618e2f040601e401f80270f7222a43d682fe9ea3136414a82fd080610147a187750712091c10284230c96493243dd2191c651dd62018fe31ce61dd49128de68eeb08143b8c03f0e7b009c03b87b911521eb49024457804e0bfe05f805885fb0a5426c8405048e0bfc07b87710a5621ec7a680f71ca6125409791d501de03c400e828d013202540488457048613fc39e82fc8ee3091c3ba887b01ee1dc47a68e539ca6041407d81091cb91dc624a812f01de03c427d9227051a1dc2729cf510216040c7294f519ce203fc7a8487b81ee21ec7ab812f23f93d5e7ab80fb02123e4a7abcfdf02063d5a43dc87b1fbe042c73b487b820a042475f477581ee122426284c30d461dd48ad916f0e4219c433d873d10f53d6639e92428eeb3bcc07d8775025e3b826ecc6ef255d21ee93184f685ff0bfc14a887b048e2a2c1d68f591f3637628e8c3ef07da1bcc8f54dd995161c9412383ad1bb23fac7ee838b247d37665458725048e0eb41028dd89f370e249414f95871225a26eccdd91fd63f741c586ef24c1376628083ef07da37642e68885112221942538fe1071649827acc2ff052a21ec5458247075a3d647c28133025e3e541c48a8b0e4a447c7cd896d0dde46a47c84f9b871246a47cd4f95848e0a5443d82ff1f0a3d645458725075a04bc09983891516447c7ca91c38dda25b27cac3891f2a46fe379896c9f2b0e247ca91a985e2255a7c2cf8508453d6614a887b05fe2a2c3928247075a3d641c591a91fba1bbc28c8bbaa3530e2c1238a8b075a37644b64f85811e2d1c045860b0922012c90884fc9eb3108c54583ef07da3f847f586f3040a173444088a70f861fa47c28123025e46fc7ac4f85811e2d1c11884951f0a3d626e3c6790b7a160c30e42ff852a14ac244887b048e108c32583ad168e04c417f8ef107120fec30285bd09ee45b426087210d323d2440ec96f12ca1d5c4b542ff90f60bfc24482950a56108c5a38131048e192c1f78205103a0e2490b808d002e007c04183fb0c0a16f427b822722da13043738721100e17343528193110606bc45487fb04bd2076102887b05fe122414a852b08462d1c09882470c960fbc77a838b0dda17344418885115222443fd881d06620a3c90b808d002e007c04183fb0c0a089c2de84f722da130440391a903252d1e047860b09f52d1629084a6951714bc8c442ff85fe2d1443d82951b8e0e240f58295048e2a2c097811d241a48c2545c24724760eb45a38a8b245246e690b808e968f091c5a34dc7848e3f7473a82031b8e04bc08e920d075a1c947f5838b0dde2a4a6e3ce7504063f74123923b075a1c947f5838b0dde424a17fc1eb048e0a5443d8dc705fe46e41d68389048e492a8dcc1330712091c92381eb0456192c2959229241a2d841d384bf05c62d5c23589ec85ff371c09182950a562d1443d82471cea04cc09782031eaa0bfc7f5838b22621b9c40c42ff9eaa33ec923864b0e020bfc11582f1167d371e14a852b09122d1443d8247240213ec1d68dc70712091c0f591d09b8f091c1d68e751fd6080c8f04b4590f60a546e38b45238646e2957c5211775470e0918389040a091c097811d241a0eb43928a930dda1bcc76091c31f2946e61c48205048e47b45a3852f075a46e2545c495023a2a3c20d8a8aa3731c941c48205048e424c37686f30f5e38b25a3d1f7075a2d1c24a811d11e12d1e8e884fa968b46e414a852b0912371c1c4820510f6091c09792af075a48a4898822b07f616f43018721100e2d1c34c8b450b162d2a898c48922614abe2959188a3730a5429584891b8e0e24102887b048e480427d83ad23a1371e102887b052a091c1f78dc72372048c097811d241a0eb43928dd9152617341c58f59208639e28dcc205048e47b48dc923b8a5e47da8dcc3ef247637948dc8d98a3ef1ce432584fb092a) (q (ReplayFast.packedGroup 6 0x10147ab8f4d0712091c1d683d308af1c944b643d39e9a0e241e98123025e395a206c2fd059a2ea494a929087a71224047832f8c220fea166c40d10ca0b3407b8d451f7d0b3617e886503d610341f6832f024604bc22b850107a60e243e187f105991f0e1c483ed0fd60bc406c87c3114e1f4c0a647eb9f0e1bcc7c543d3a0960f4a22bc40d10ca115c0f5832f024604bc12382fd0c3e49c437383d307120b3428d811b11f11f768d985ce859b3e1c95282cc87a70fb43ee8f4f049e4942197c86105fa115c39c8865081a350c28091ed0c3e07ac19783891b8e0f4c3f54dc7a46a416c7c28e12865f47b40f58fc520960cba6a1c08b002e1ce427d8495242921860f5840d048e218222bc865081a0bf422b840520f63f5c8428109071208143798f5120f642143798fd7071204248f68e2290cb190417e486184560484475440d85fa187c12384890a5a10344328739240249c427b812f0e1a218470883fa910f221c0829298910f39bc07f8f4e90c3103443281eb2402048c12382fd0c3e14b493886e7025e218444387dd03d6350a443c389251d219e86f87ca90cb21842068886901f0aa4415880e90c3103429682fd0c3e091c22b920103d649c4091812f0dce482c6e3440d8a5a0bf41fe863b081a115c9008133025e447c7c082f112b120663cd91e50f391fc60a68861094d1f7640c8f4e865f1f741fe87eb065d1f1645487c48fd70ff43f58f851b751fae1fe8e1f209e02fc126815100be1f6694387d8865f0fb46788fd1094e219c439881f065e0bbc1788f4f092a03d494e84fe8fbb0ff41f783ed04ae093c1c48fd11bc6129c01f886710ca21cc44887f10f624ad402d43d387fa07ac825838907a608c43f543d387fa0fac04886190c3600e41fc856f09fe11143ee86f307a638823eece1f07a702fc0a883d30f4b1e943ee47eb87fa0fbc82786f30fd63882827c3fd07de387c3f5c03f017e05443ea87d9115222443f587b1254d412e7ea86f31fa13efe7df810302123d3a7dfcfd101f63e1a711ce231f0b0fb428d8f849f2b0544430d15110c13e162538861017e22a47acc7d502a1395e0f58f590c72395a7accf8f25520b327abd1632111350e6a18ed89ea3048c09788191f193d367ea86391fb1395e40c8f8a9c231aec07b84c3085247249498cee9b8f3f147be8d43871220625d4cba920be190c8394ba98c7218ec8314887880a3cda26cc22b032d115e22b905f080241c222bc6270c76418217ec2fd09b2221c22b80f705fa0a5426c8405048e3d3407b8d451752350c69f4d45892a04bc7a84d43891214ac2618a8b098a108c35191b90e4204c47ac4ba981ee3a847e08ba901f2122429584c31ef604bc90f4d3fa29e39ac72b80fd1d392ea67509051020e3f0222bc2fd09b2100c22b8f1c968f06e402f488788063c7240dc7ad0f7322a43dc4457852a115c26c82fd10363d5c5458247075a221c7c2841b168e3efc82b839112bd2d1e5a38887083614047ab824715160eb43928dc71752010c8f6802d248201ac0348133026209041738d3f1a860e4437592609a87350c6a282c69a7f34fc6a082c697533e548258e1107221bac5d4504b848e06e449b891b0fea3f9e0c081ce9f2b4a148294f85852a136417e845710363d5c1238f4d1f0a04bc08d4887848e3d5c54583ad0e4a221c7df9057072225a2443cb470842108c2808247075a371c7ca83e7110d3e5621185011b8e015475148879c22221c7064ea3817e3a7e06288e09b8f0fbc1f68dc691070e44375896c90370a5422b82fd091214ac211881b151646e4098860509ee45b426086e723823c7c4418b4783ce08048858ef891070fbc2e6888311521fec7738db724322cae1c88f2290370bf47ab84d888af2d1c17e829509b2091c22b881b1cd63a7474f81ef16560eb43928ea307221bac8494b2b8a5e3f9a443c3910dd62f1240dc4d9052a0bf45a38457048e221c7df904f1036192c1d690570722148494189649037091c0f6881a910f136414a82fd168e115c5458f951656106c4434dc79f7a371c8f54887840e0fbc03c87bf0f7221cc45488870f5a172c2a9855b1f3646741e180371be13e5620f820707de01e43df87b910e622a444387ad0b9a3e6c1f38f949657081c5954fe7a41a47cc8fb4fc3806e0f0a7cdc02719ad3e5670886eb1c19371e7e186eb1f79115e20283ef20aa3f047509051040e01e43df87b910e622a444387ad0b9a1bac82c852f08ae48947074457807e115a5a3c2fd052a1364123852b1eae2a2c1d68b471f2a3efc82b83910a4e25925a3c489052a14ac2118b470262091c54583ad05fa39ac63b8ea30722485c302808d09ee01348b68dc709821c8434c881c9f2b122414a852b09b20bf47ab8423168e04bc1f7820722621b9c8db4f57880a3c827a9c48909853d460778dd9803a022a6c5c6df0e892cbe37985cc9657091c40d4907804e06e403b887ba1de097a3f4c02723991f6e5958b130eae2cba3bac55303250bf63ba82fd09b2100c12387db01ee1fa408281091e9a3aea3f4c0f71fb6042c7a68e728fb71dd417e829509b2101420182470fb60e243f4909510f614dc325842107ce091c4838e2e90f7422c211864b075a1c946ec90968fd30a5426c8403080a0bf43ba87db0712091c10287e90a0247448468d8b075a1c9443d4d8b8c96) (ReplayFast.packedGroup 6 0x4c760588458a18716a4861531b8d4215b292bd25707c14c66203880aa62f03e4242812709ba21b443787c51062035c00483ce9b8f022c6e3808ca62b10d4342531386f648b2988c15321994c3e1208243058d4c363db882d0f7e437c453800b2199227e021889ea61711840a55309826204cc1634dc78702371a85ec02f008642f2983c4312421473e28491cea60b08c40465303a5f20bf284dc2fd007e100c224909aa60304b497fc3fb01e64bf6371922ca5f7122426052f98f5a1ee444e444f889e10d297bc12301214bd62268434902f02dc0a5417b82f6008a332c2f7102e1992979c2ad02694bc6093848501ad4bbe2d881dea5db012c02682c6a5d700dc24c849720ae0f1a453c405114d115e0968456a5d308540c752e78a7a265a972c01f03254b8e8e490d2a5c316bc0fd81e3217601e296fc4ff09f24b7639c853ca5b7206c17e52d9805e01a296bc053058d4b5606288c6a5a716d486952d1898e03cc36dc37d0db51fae2b491e485eb06dc86742f385e60bd43f552cf844200cc03f52cd83fe01da965c449258d4b262b98bce90c7112487e8863258f10142b983cca58b1ee403b52c38b724b062db86849c271afc70952bf8bd60fec373847709514af635482a490c720c443152bba34a096a95cc449079d4ade35f850d17f14ace2068685255f16e41fd52a78b6220e2952c5e90bda1c4432f529d8cfe115294cd0490c2d4a560e7891aa52300840c8528f8ad23f0a945c1ff036648fc430528785be0a82942c1ff036649c68ef881b2395498e00590b0a4c3157c2b283b9081a131c928c5d907f5493e24b8684a49b206c03b524b8e2e10341fd524786f61b6a921c81b00e947962da821523c948fe40d91dea2b700c48ad523b8bfa223444790d51062433491ac00b07a148c63858684a4531c442f3522787ca15a48ce52258056055403d90bb2199487e16d92198d560a8290bc21b220548363db807aa41700dc2b483c6a40b0dfc3708748a40318b487851fd8a8a16028fbc6e7095147ae2148454a3cf16d48f2c6490bd1462e355918aa3c311fc06d51cf88f2129287ec47921f9473691c8074a3871edc03a51b789ba46464388832a31b15942f686a3078d058e2d181630b3945be3518722a2cb20b43d55163885a026a8adc3e5009201a28a8c73909ed02be05580af0045453e37385cea2931bac31c85d0a28305540ef51318dbe1a1287ec503094943de353856ca1eb154c21b83c6a193012401150bf8136008a854c5530c3e172a850c6eb0c72173284fd12707b5426e3d5882d079d424e84981de808b011403350979f06172a849c7f31085423e3a48796a0ab0b5482a507b90262092839c159004541862e6905987ea129a82bc5630ad61a1282ad0bf0729287e34d85450ad922b6018804907ca01aa454d0b508fe22a406b42a9855222da454c0111015229e2b983d0914b0f44451c5fd1143224c41a489f805e0714033489d804e01d244dc23f0119225e10391de912308fc047488b809e024243ec6e106fe48b243bc22b11d507060e081c9058d21d6027808a90e7010c854486b87fa104a41ec1e9226d1cc62378a1e8aef1ac42bb46af8d5e1cc2399c6af0e651cbe357872e879b0ecc1e643d187660f42148c28105210f3e1d983ce90570d8c84d46db85121b6a40bc82b102d2086452883c8553229415447f390421fca3f3c8210fcd1f3641087cc8a8722a42a14839915220e200ac8a900291f8645487e0890f21d42434409912e102242ec8ad1135204e4568812903f21cc40f48599122216242bc8a310f9214e45188569063228c4184427914e109a405c8a710152116453888a9083229c43546659142199241fc89f0cc920f644e86648a8721dc2a1448790ba121a213c853084d1026422840887ef20fc1fb483b907a0fda41cc83b07ed203642083f6901720e41fb42a9901a0aa23d0c80b055100563d080148f1f1e3c883436f86de4632829c6b922c9413e2189190a0971ae48a050498d7245227c2c6b521f93d5e35a90f4944f1ad45134f518d7243da0eac6b903a91d0635b874086070a24181430185120c023a4c6b70e911d0e35b87428d931ad436446c38d6a1b0a3a3c6b70e8d026e146809a85430a1c15045838d72160a2c3c6b90b0d15fe35c857e9e9f1ae485045818d7216022c2c6b90b09057e145815e9e9b1aec84f44538d76114a22dc6bb08b5115635d845488b31aec22c46778cee473a438c89110e1395e35f85a49c4700dc2208e218ad60f1a709c72d18511036246840c9c2311241fb83cf107622a44174de3847606b26e3c23b058d224e43988928bff0fa41e140478e5a17fa022c045008e0b1a6a1c5a90bfd1f062b9859c8f6b20843da40718f822084428841280df01bc00b8070975314c421148658de6129a430c03f23951fc605f851b02a10bf601f82fe859b0b3417e8f188fd70aa433290c910150bf617e83fd0c7641220cbc3ed24a1063e0cb801b031d1f4e026824101191f0e215849a88af04ac163440d89161a121e9c0050016015a166c2cd25160b3417e8f2507fa0ffc31d906c859b0bf41668ba907fa3d341e980f701f6351476c43d385fa0b345d483fd080a3d5c7a68389048e0eb420683d308ae07ac7a68389048e0eb43e1812f1a8a044492747c38712122447891e709f6048c72b43d387fa)))) (q (q (ReplayFast.packedGroup 6 0x5196a35946903ce0ff4796804f08160ffc96b8cc5199207dc7908875011a04c4a328dc704d20a5c2b4818ea8d707cc782546983f63d1aa33c7130bdd5186a308e4f1986187c1fe8f2d009e102c1ff92d710ea04c4a3286411e2551960f38cc51992371c0fb81f31e423c14a31c39f038609faa30d1030c6a19047a3821b1e254e16244852d2709330e1fe8f2d198a330c9f98dc2a8bf041ca2ed40500f1331e32090f09987009c03b87b910921ef491987bb22fe1efc86f83fd1e5a013c6618cc71de6149405f82ff0832017c005803b007a0fbc0ef81e3046209341b480910472048c169814ea8b704bc43a4197832e3c8296bcf3308023d0a028c05125ad516609780f4a8af18f420c4a8785e22a1aa2ac0c50e61514e01a83c6a8a300f4404544f880a0f3a5aacb6308da2d52a26c5270a1a3f8aa25c41103ce4deaa24c84d0821511e9c7805ea88b013c1ed48f7857a0ab406548f5920223d422f88f6a5cb005c9725443880218c420954418a4a1042a1fc021032550f62898410a8770c244a7543980620f1aa1bc46d132950d61c489b880c301843dd5433841201eaa18c7170e1a3d22a17c4b90d461c7aa16c4ed070a1d1aa15c11500fd50a603283e8a84f11543984b39a0ae2cde01b83c686430c84193831517050c4659b830b14c60c1c533430b966e0c2c1888b38a84b08549ea542387fe142c208541188aa0f8259bca65166e0c7459e4b41a8223a3259dd423169a2cec1838b40a847508c59e83131671508e186831f166d50860dc81b71a11507e05380a30045507630483dca83719149ea5419815a008aa0bc57907c150561fc86b90d6e1872a09c6ab054524e649d893908c6250a5ebd41317ae28542318a1a97af119c2328bd6a8272f34509846f17a12e8615586c886570cac1888ba0a2d3142c20bc3ff082d2fce0dc81b51bf52fc64f889ed0b8a27aa5f5c3f917cb19142f34bdd8b262a9a5edd16911552bde1fc8af58d721adc30a4a2180a20f72398ca210e622bd4232846117e52bd65f8846b17f11cc6236873108ce2faa578caf115ea2f6c2cc8be495eb165c2cd8bdc95e32bd457b859515e150462248e92a81f1904435540d8c961072a05c5a90802202aa04c63b08294e669cc8414a80f040423f80d6a80b43ac25254039092104aa00c47907fe20e29ffc38104894ff628b8410a7f703e4103807880d301a4035819d21954fe6919814aa7ef00b499853f5822a085c04251afa35e01ea9f9c03110e70f9443953f18806112498b53ef8f9e10529f6c5af03c54fae01f83cea7d318249f3c1a90b014f9624a80f08db3008c8d881a3058d1b5e36b86d907f54f8e00b801f03294f8611b81e08f3b1e743cd8699144d4e06015855b27014f7e027808c8e5f1b3439753dd86ce0e529edc6050e852f665ec8af715e6162c5784bd9a7b616642c98bd8a7b72f842c68bdca7b30ffc207916b09b54f5e31d886aa7ab16d42f546d58daa1d12823c479208d4f4e24483fa8bff00dc2ff53d18c92185a9e7c4010c56104a9c9c3b327254f362b993c6a79700fc9e4c8a70c564f129e3c59f0f4620d29e2d38b10d530463968c10a787041c9c49396a7830e143a453bf8dce1302518c03314614ef68c984f7070a1d0a968d2d101dd4eee24484f8a7730fe42f453b7891e130a9dac04b073945462969150a75314949d482fea7674ec43e79396a763009c9d7c10700e94eb68bf82fca757149417e93a9a71e10429d3c48f01e54d0686a87b90b5e07ec41c807708ee00149a080f281a343543dc85af03f620e403c807701a200140f153a587ee43a425152c18bde17a436b92c0a74743f423c9322a74319fc2df539b8f724e6c4248410a73f16e42db8441273b10fc342539b807e1edc3dd882d22fe016423283cea733202c423539583ea4e529cbc51f08214e5631a85af0ab6172c9bf87e78fce22229c8c63527214e4e45385a910754e4601482f510d64e3e3da8850a71b07cc77c518783e6461a9c2c71109814ba62b492e88bff15a42ff537f82aa05aa962c3fd004e4dfc9629384a71720c442552998b6a192411f87d3253217a29c4c7cf00e94e1601f87ad105e4e129c3d27509554e161e8859110c14e0e2d785cb24e621aa9c0c5cb216601da9bfc02726fb21ac9bdc7cf00ed4de623f8838a6ef15141ee53758a5a13129b9c5b50c314dc621b8470a6df002c02d536d80120bfa9b5c23125ed4da61f487f4a6cf08dc99f5365a18a05aa9b1c02921354d8622484dca67f16bc42187cd0fe64cfa953c405254d4d7e6e3935d8262022a069c0d302954d6e2a28684a6b31f1486a933fa67e035a9abc49309224c929aac5af03de4d4e2e5919710194d462a481a302bd4d3e2d7880a907720c441d534d8b5e20e29a5d1ed26930e049205347826647b29a2c5af03de077a9a1c5af03bd4d0617781e28db703cc36d80ee90e701241ee887307b54cfe00781dea67b0444040533b8dd61484255533985820912980d3010e514cde26284c30d461b5c34253358dc64c4a370c6e106fe1d0a999c12f23d94cc610d8082a65f2164419532d8a9e057a995c42908851f663ec814aa6530ec42df53278932125c99252fd825e1254045808f07f6007411e92fd01e94c962af85650d094c8e87483f6a33f467c0345321834a15340af531f8d3615b25adc44916b5) (q (ReplayFast.packedGroup 6 0x649805527844217b29cac0292729549601481b32955548e46d84671309548634e86c2aa3f002c0b5551d887e12b492a551b8802189420949758ae625d2a8cc0271f36206c50a5517876611e4201880aaa2b185c30d83850b7a13b43a25395836e4e52a89c0c51191544601f90aea89312941ff90e92891543e01883e5078154362148452aa1711e498c55098b5218842e552b98c6a21aa8a1c04311350cfe19f924690cb1414a05885f10c941ce0299072a15f100c95c4e538e8e450c1bc835c9a7f394c69f48298f7e01da349d0af26fd0e56349829285af0b5c344830d0da20e5441486f6a28b07d473a48af8d321b0a412c6d105ed1e9e1c187468df30d6c357c37b06050d9e3668367100245143d388b1104a22bc35783950a121be2a83d0ed216a07840ee83f5001e036aa4fc893109e10528b8c47f293e45c403c46d38da61abaa12c6492849541630f8276aa031a7ca805503897e0ec488e550185be1b228acc6ab22b153fe32987130bd553f68bf8056a9f70dec88f54f98e3a17aaa7bc501082953d60fd807aa9e718c420c54f192ca1e3c4ca54ef8d7e2652877c25f21de01e2a76c69d21f553ae1a483aca6c311e49b054e9820e01e2a73c02f052e071c0c654e584b60b4c12e54e3822a5342a70c11100fd537e0aa90cca59b00ac966471b8e361a12a6cc48929b1537607c8074a8a300eca2854db809e008aa6cc52b09f5535e0fe948aa9a300cca6854d5a3924f4aa69c51f0829529e019821d0105482623f82f1294e003c90454d1843a01faa67c2e1075d4f862d893e0a99b45fc425921aa9974e3c20c54c9a2fe49faa55c03f295621aaa63c2dd053953162d8815503e617f444a81dea98714942075275a4ea129aa60c449130952fe11f93dea97b15cc57954bb802e01fa951c017254552e600f8ae907b90bd601482f4a96f10143d748a3880a228c3d754b58e5a30525e0cbc10ebe302aa59c5fd112b1fcc44a54b188362652a57c5450afd52b68b2805ca9574e3c02d54a986ca08e2867c02d01050fce01f90cf22ca229a1f8c3f100220fcca5382f10f971f2c86f81e2a94f0bc408180daa94b04448f154a385b60a72a50c10924a5527e08080d6a93b159c2b08684a937141420b54998de616a48d7549785ba0322a4ac4010c4a1052a49c641083152462008412853706440c7815b05361a12a47c5af03f20bc41fb880d0f92437c06d800f27d952361118084a9170e2412f51b7807e11248db83cea91311fc07e80d6a90f0424284886588f22192a42c10500f5482685a90ed01b248240ee548383de18ec2d79481882a51fe93985caa8eb0f8c1df540587f2175426347af807e0f421e5c1b300b5065e0cb8f370f5e370c01883e707860f2c0368f2c8797065c79b87af1b860f9c1e5840328e901b602483dd0a8a16047a782c1055e031c03647af832e3cdc1e587af0a563d0c2018f2d07c6013c1ee83db280a4fa643a808d0162115433f93e8a80b065c79b83cb0f5e14ac7a184031e5a475e1f18420942b081c03b47af832e3cdc211861f142a393c02a8ef30796065c79b80c52206444405f81e7022a236c79085271e96195c3d78f12942b3bcc0cb8f37004e475c03a87bb22fe501450a841ca80b0f8c17e8f2c942b009c77991d700ea1eec8bf8055032e3cdc06280bf142a017c29381b9280951f62af8565081a13028ebcef3079603dc07c81051dc23c8424784c50dce1c7438a8f471e9607ec31991d6a8f71ee4a3cc1ed00ed51de2938a14a8eb3d0ca39c52b083d51be10391d6a33f009c08393028797065c79b83cb1b86139602191ed00620f9c8cf43cb80aa139479684031e86065c79b83cb084614bc77980c5017e23847a586bf11c644047ab88dd9192165c46e43cb80aa065c79b83cb08363bcc062912d817e23521e5c1971e6e139479e946f0cae3c4c0dc83cb0a363bca1e5c0551e5a24840ea89910796261489688db28e302fc779546f9e96146435f89950d8644047ab869d12422cdc0db8f04a80b3d2c32b8f1289cb139402781971e6e501443a83e307b651b6214946b81621152a02c1971e6e013c1f183bf07ba3d4404651cd817e273a577c3e30781139679e84e515de47341e0819707c63cda8e6cf47032e3cdca0285010a5e3bcc7a586eb239a00d472751cd804a0fb408384a7239a21a2a02cf47006a501401b8f04a80b393c0cb8f3707c608340cb8f3707de51aa577c4e51e8e3cf40cb8f3707de10dc1f1940507b6113422186a707861fd401280371c9e3c141068aef28d7107430f938095df14045778ef2a80b065c79b83e3002e014c1e186a7088619fc226858107b1330e04c843495df0fb40838aee89cb065c79b83e309ca1082577d40500f513960cb8f3707c64a3c78286551e2606d40f486511e963cf46628cc90a32139457785d3233a073c55a4aef87f612449ab83bf0bda21ce351844289cb065c79b83e3251e3c1432a8f13036a175c2f0919d0786073c00b83db07f613945774197832e3c4c4398cc303da393aa30c525017e511c20c4cc3a8d221ce0cb8f1328c20ff47968cc51986393c01a8ef328d621cc6e1546b809e06e405f805f0f6651968d292d7a60a096a0cbc3fd1e5a013c20583ff25ae51946618e4f10ea0234091812f04623b84888910301ee085c0cb5465a8ca393ca34c1e72205) (ReplayFast.packedGroup 6 0x58c63119630ad3b45f4b4e56a183f6477ab4fc31f12615a762d486250b995a6e2d486250b9546de08591b6a41b0bc407f95072419032615780c8ad3314c4a0655e981f2049caf44b458dd62d12b4bc48f022613126a8d5c11aa14bee29592faab0b1894ac248178246205a030c1b300c24b32b4ac50f2c0d4c2e22e930aaa5f1424a97569385e2541ab48c3ff1e815a3e38a853aad1b054c0ef51af8dd646baacec4032b395a2e0ad8022ad13580c77e568781f23ccc0978ed895471664551568583521612b41c48f01e95a0607c92f0acff0a5c176566f880259baa3dd47b10d559f616c82c6acf707ec03b567987fe4252b3bc0f91de159d602783dd2ce74f7c0d493feace3101cace53e185e24f82b37c5a90bf959b68d985d0acd7048c43a5669a2d2599e9c590aeaccb49cc2075663840a1bcc2e85661846e16c40aa9092acb7596c72a565f8ae6167ab2ed34d093e58eab2dc485269959664259168acaf142c4c95597a09e0f82929c38b1fb147a607d959723d2494a7cac509290e04247ca56558f8a4bc2b29c5a9080a202ab28c5a9080a20e2b27d1a52c59593606582eb12f120fe98c8f0e890f121c41f564b8462580ab24c70d29a948260819208ac8f1b8c18056458afa0f82b21c0fb2b2f0bc4acb536fa6de059ab20c63b040a522ab1fc15b0aa158f62d383faac7716bc0f785ccac730e24b165637835e064ab1ac14314bd4bde01c92f6ac67145c20c4639871618e29bac48926e958c62d485ccac5f14b42605061840a1bcc0849060ac5b08dc0f5825cac57184c1f054f7a9ee13dab14c7270f2d167622f859cac4f0d3c0c95561818e019a950d5612542019aa05c47f28152ff660e846717f94ce615e9338ac4b0ddc1a483a690cb11e443252a1a4824d749a392a0ac4743549a15621850e0a2c0c9561f87fa0ffc814561d8a3e40dab0dc115044d58662b995d8ac2f16c42fe56158826584e8ec825aaac34d1c9ae960a8c87190cab0561185820abc063560f857604d2b06c1eb2915582e0e381bf058d1e8611982350f4158262a990c0ac0f1124af05605814a0b1a958c2052561039e05580e6a4a7049c92956038b5e07d48a056018c4a1004a6155ff8c6a486aafec84922fa4302afdc47f0206523aafcc37b048957760f595dcabb316c4aec525381f6494aafbc1330486222aafac38306ea1e62af7c201232e16bcaf790c0abe708145974dd9825e376407a55f1a09e008a860c1ef218157be86f87e526fe09348a055ed88fe57b2922c23127bd18e610286390dda49142e655dfabbe1742af6c0fd094957ae1218133012157a61c885150299579ea8b885f290d025604a80f4abcb043c11355e39f064502af0c127090a1372aefc25f22fa1feaaeec38901f60bc412e95070ff1576e99b83faa7ff21d49ff93deabb308dc2fe40e786fa039c09a55d78722097aa3fd47f082d44fe0828eeaa273010c01791b09db708f4047837704f5062e89c913f1db505ee0c5817aa523006494855d5850e0a2c0ca55d1ab2a574407955d381ea0a34ae8c0992585573e2c7899eab9b04140858fd0a1d743ac03d535d80964d72ae5c47f0202129aae4ce1d0a22385aae3c3f90bd557160268dc6ab8708f404755c18d721aec02783e0a80b17bca0285ecab7f041478d55bd9dda042c77355bb9f82042c7ef55b981fe36ba800c1f303ee4002adbc47f08f23752adac40107fe4232ad9c40107fa386aad8c3fd07fe385aad7c2190e3a17ba9bdd37b082556b620083fd1f9956ae7f685111fc956a635c83e0ab4f0864a7c52ef82aa4bbaad2c107239d568e2f383f909815686200862b081d567e0f98efcab3b1214405559b831e4f8c134808ca63311e42d89318ab3300fc4535581838656029afc04326bd565e242812701b15656146828901e5564e2008196ab2304bc045524f8932493a20bc513082d563e1fc85ecab1b2124a4d558b8d7e11d2ac4c6a50541561e9f78074ab0b01dc2008070ab0715cc4515581852e063aabfc6a9053d55f6abc83e0aaf700e498255798d7602c4163557786b2037c1b055758e261b52ab9c27904f60b840e84047880e011a612c5730c521cb46125541873e09faa4cc6292a814c5ea8b884686cf1d441b351b7841e52628b0c403262d394e8b08e52a2e304048b842d78ec60b5a190c403236d0c2e190830aaa070ff49cb5381841a4e02912c1ed24490d4e1a9950287e3004c1f85485804e5212ab8c6571751150e1db8542884f0ed421346d38a9e556a1b6c36d0da555be34e86c8a2b304cc1c18090868b0d148ac556d806a0f02a09c2dd282555ae054916ca09f1aec827556985060a14ab3c5b103c526be4d6896f0ec626baab2c2a1031d558e24783faaac30e4412e555f8e3a553aa3dd47b1091557623c84dcaab71b8c2df44e1a2d61382882d1050c2915162a28f4eaab3147c252555787ca4672414d0df105155561f3919caaa71234992555187fa1ebaaa7c48f0226131aaa6c2230105552e287844908061372aa4c52b0845551e32a8420aa8b47b49ff9240aa87534c3e794e8aa8315cc4d0553f88025102a9ec525292554ee08d9110aa73089c8815537895e0feaa9ac3ff0a0a1042a1ec3ff287954ce2228472aa6300e417f552f88f2129aa64d4c90f7554b699c8134aa5700e4a94c12301154c06088848f0102))) (q (ReplayFast.packedGroup 6 0x58c339866707ce5554aa3856cae3b32d40b1548191025a6a0e4c23101f207ccb8e416380865c9427281c902c6450c78281971c9e3cdc77993f722063d1c0f3852529014fe60fa94808393058c8a18f050062058c021914300565d647a18f371de656449af808b1dc2072409180f900ce01d405b87bd0a4a4fe2bacc02b02c6450c79b8ef3287a5c0642487b92e015d562a9937ea90316bc2ad86352901058e0b1974b80865c9601891b0a86703fc84b5179824e5c9284bc02b28653ffe7c28c0a974b143c2248bf682c7139484b8163005a4fdc02191432e964044315910327e6085c8048fff0ae645e4ac8934723da49047b3911f2eaa09941788ba4ae97425c9f98efb02c6440c0f386212b3f16a42028573248208c4ba5509789ca058cacf93f7212e4fcc795509782c6440c0f392410462156c31085a9212e580aba8c8810b954a76574815f253a0f82acfc16327ee101488181e70ae6567c9208231296618ac79a559f8ae6440c10b9111079200b49fb8043228618842ad959f2b2247b4920811b2eaa099424483fb1832578e2a385bf0cd215b2acfc6210ae60f248bcd103005a010c8a1959f01225d548bc806704de2682acfd103293f079c8a1823b0b0a5d428bcd111005a45e405282af055a04d4a5280dd0046057c33f866b0a92110c1e3416389ca010cacf81631d02399c04693f31cfe15cc292862b080208c42d8949ea96b4fcc7224163a7e6058a63acc151f0a28ea0b1d59f02c63912414c6bf181d0706754972300ce3abc29d8f850e8e1afca5a4163a482578c414959f047a08ec1188e470c5615cc20297591cea16c42fe888f1062215c96581631ce61afc9ae8e79038231d2bacc2311c8e5d4e3158573080a16c4292949fa93e17f2acfd7532b3e4fcc77d559f8086567c04682310c5615cc202886b2c2f213c4499616aea707cc414574d88ce237aacfd59f10515c96242970e9053010c9f9882908025c94ba68e7f0c5602342b982310b625d2eba585fcae9b20a4b92924127e6450c118823b0b0a5d3473685b12282149486f884f2b415d363159752ae4b20a4b9293f32e9a3beab92c829080200acb9257578c565966b2c92caae835d0403b48299c8e20a477e56898b621efc3db90df105a5a22414c82924815d560ea858500ce0abc8bc4829846200ac2d8882922815d4e2b997519342099449f574d8c565d1aa59c5b129664bbab87c4492a96464496355e3808616a49f984e52bc607d4b8784010c4a07ec73f8e670ae61494ad0884f2e93224c98285fcae1f07ec74054c3909e530a13ac0672e1e09d2af1d3f30086578c77e97491cfe5d34046574f882e211c41692caae9b15cc31085a9046259bcba5c88d111e43544189689ad12077aba4c62127e65d1c77d565990625962ba3c40126f60004435938b114d5a2600588a6abc7010c046855b0b5208c4b4495e32d355a262ad86210b52172c44090ed2d115d162ad8abaae8719ec39040a981521162ab3c1552acd5d063dc96eaaa830864aa05703a4e65a6aaf0c1f526fd21be22481272bc2121407d886d10de1f14418970301ad5cfe20d8bf6ae7b07e4b61573b90ce0352b9cccc1197a0b1ab9bcb071802166c601573183e23a6a63ac65303ce5c8c13f973118ea0e72b9ac5732e671afc3148c2098eb07c463a573183e231da5b4c23125dd2aee5b48abb0b262db29f8c50f27e13e460838f909f2703e47c94cdf8c7a337aa08c6830cee50423bac1530ee95cbe07c8edeae5b33ec67e82c6ae5744ec1ac572384325c8aadfc1072b7d5ca644985faae4f029409a57258c564deab91c6532dad5c8638e9696ae3f13ac22a571d80f642ec977471b8e2a5a5a384c7090e355c6e07a80ef066a0cf413f56e583f65b92b8ccee901f23b5ab8bc1071e6144f6338913cae2b045c47557138e425c4633585beadd307ecb7445d98bb21302b87c0a52149459eb688db09a33459c08380f91ba5338667081071a3156e6adc8db681b3035406c800f07ea078ab86c1071e75562e291958aadd307dcb74570b9de2041478f570983e63c0ab83c1c3037a0b1ab82c3fd08215c0e00490ae834f1b640d382c6ae0307cc03b56ff820e3c6a9c6c1f727195b7e0fb96deadfb07dc78c56fb817e3bc2b7cc3ed07de200ab7bc2ef2acd5bd63779046ade714ac86d56f188922fee286872d17f54e6e1fe939aaddf0864a3356ed87f2131ab75c84928813d4e2958f529f2303e47c856e983e63ffab73cfdd02023d52b72c1f320115b8e0f98fa8adc31ed417f56df83e637c2b6ec71d0bd9459e8b38de4adb737dc0808dc8a80b1c74a024487820a3c82223c447090d0bae17580c6adb30de430c513fa27e3c62b6bc3a304fd5b5616282b3018d5b4e143828b03195b460828db6ad9f041c6de56cd820a041c70656cb836e4dfab64c1071dfd59f6143967cad8f013c0de857d1bc55b16108811325221ca2b61c2f127da003c06a56c1874609da40ec72b103a1d643af8994ac53199c33886b72c515afe2df83faad7b126c1fd56bb8c42560ab5cc6e706b158c63769630ad6f07ecac2558184225602b5ac84f2a35337e288840e99bb337466f82c6ad671bacb1856b1842209dab57c3f721d212a2028c05108a20f82b56c6b70c355aae23c84a2ad53106c32c56a7850e0a241ab56a582163cfab51c3f50945) (q (ReplayFast.packedGroup 6 0x3c9406280bf09aa44fc10881fb1195135620380270b5201d43df87b70f761ef4449917f24660bfc93d800d0246202c44584d50462350ab5bc119118d5a6e2a58580ad1b19ec2df562f804e5ada9e1c02b278546668cc807883ab0754a578ae90321585e1069584ab1b07c48a055678e5a54feb948834a2e74eb43f64483a2e654fc24192171de145cea9f81571b621dd48b9953f1dc5554e2a99368aa7f45cc24181572a7e554cab45401a8025632aa9c8552aa554fe8b9953f090610140ab93cb2c2e444488181f50ab64fe410b969b0a3e36dc4408dbd21da0444ab382f11b5d588e10b9102ac2f4f2cac5c1571b6555a690b8dc0aaa7485c781553f8906055c8b98dbb1dfa1dd490b8f34a9cf0e7413f51739462120e2418e470906055c8b98dbaa98704bc0485173804e00fc241917302ae530cacc96e1106d530e1e49599105e45f42ff8fd50b521884a56855303f6172aa56c3e91f8513e624a812f09f1120e0ab8483279636529dfce23006e0f1c2a985630b9210349df4483a2e6055ca5694c329ce18ac2418dc0a9cf0f242ff44ab8dce12aaa61c4052757009c9d554ada72652b401396b71de152b68b983c902ae17fa9afc7112b4545ce8b98efd02ae36cc71f8405004e4eac7715173a2e64d7ca56539b8916554a9afd35f273607cc71e539b9c7a00a49cd8076a6bf00a49af54ada95a3baaa5bc4892c5d52d6373954ea95b45cca4fc029017e150aa1ec40d0a5a13043cd843f0e6e1a128b9d173278f055c6ca5173aeb245ca9c9c1571b614dc6315802b03e64dea956c1552c064ab49f6535f880a4eaa948c405089254443969235906621c426d50bd83e242f28c5c495025e03ba8b9c1571b7521560148854a28705b41899566a17b0bc4ab34b4588fe03f45a2489f807e223e202939290ab06dc1f94831876611e440ac83b2a211ea613e804d0739058e01481628eeb15cc31081b70ab64f1ca5b468b842e043c0424543807e06dca5688a68903229c8b985ca887b1bcc25543cd8a8e16fa13ad31910be54ba0f2c4790641072635282a482c70bf4106924c82af450c0ab8cc90392055c0b190bd22860f9479641c983ca058c02197250392055c44f81c5228609d49af82dd25d23d1a13ac3fd016e071413a8fe51fd21124285920b25d210dc8c584712e4621647f6884d19bd09d67a18513287a212c4298f4708924dc490541e583920f240ab8163038a227c02191432e4a13947eb908524164ba4ab5950123160b74b91935f211214ec84085150d7e11245fc41c982ae058c8a18a311c9e010c0e4815722860794ac88ef307fa0eccb7580d11dc107960fd85af02c607240ab889f016e450c0f283fd1fca18d4224850b22d22124423884b22fa20b442985cb079a162c23941e59e8650f442488470f7220b424080768393055c8a184e51e6d055e0ab82b3058a058c063889e838316a420285fd111a223c86a8831246a4d0a0abc163038a00bc44f90bd0086450c0ab843d08160f94b928a31038239b42b981c91cea482c10a856925d20644a80918b05ba2ba4b91935f1cf214ec73985110a8507260ab8163146207042d8843d008618ac85e83e51cda15ccb9281c5005e227cbab8e7326be490417182dd046259bc446917d21aa1a2c0f381f903ca39aa0e0c163146242f4021972507ca10f42058157038a00bc44f914304ea0724755852524164ba48c582dd26be031c15e81c08393058c85e83e5008610f40e2802f0eea0724118975308791dd6021808d0c5615cca4f427582c628c40ab827500865c94a5a41e5831a063c0a9855303ca172417796b884eb058c85e83e5008610f40e2802f0eea09d421e85730c4a1004b37889329851dd62b98043011a1894a4f46ad902a0bda21ec15709ca058c5188e4682af058c85e83e5087a3ba40b190bd07ca10f40ab81c5113e1ab4a9f80b71096214c795920b25d210dc8c5958b2e463cba356c15702c642f41f2843d038a546c42487b922fa189420081fb26f601e4b4d800701ee0414b8c855326823c5c10892908d1745f486a969b0eea4d0a2a1c6bf181514fe96196dc887b055c2d8840102c6071401780430ae618acba393cf03ce213c449843c890707ecba34481800242ba0abc163217a0f940ab84e51e49055e2728eeb02ae1204021972509ca058c0e2889f1e664d7c16e92e91e6912060ab81fb0c4216a42b980432e4a139420281631e6656449af924101163b641189687090217f40029623111912060fd94f5241a1efc78c90df04225a34a73415789ca3bac0b184e50766227c05b92cb0892143c417883322c221642388473086e1afc9058157254e07ec23c8f8b210e41e4b7e87152a9d10f62fe82758462072613a809082af058c2878449113e02dc965883310b211cc35684710d1620bc86a85730792132c05483b3038a450c2d89569254e11e42408483087a21543d4853f02ae150c2bf8599160d058e8a181630392332285fc7a30b450726b0b80310086058c33a867305860b14b8e81c92e023214ac8815f217d5c06ae0975718f5585e018804302c619d4339866705860b149fb856d02be514c0118443294a026a0e4d71d0086058cae096171a1e33b4015862b2e02354cac892410392334ab80c02b2e02105ab0bd71d080215cc315924110d608c4b0b57598c5607ccba3571dae3a) (ReplayFast.packedGroup 6 0x16344d0429185120a1c304861312b6254c4d4830705212cce01b975882772ccc09d8c91048e5d2c9ef82ab02c20adc0e5975f259a1ee442482070c76190c4358d0b193b08a44884b3399225d7c96687bf21be592a148c3670521190e64e87b91092332cbb18c9519222ccc3219593082a14a411b8d908c87324412382b505560ebc64e87b910921efc86f91a519965d8cbb0975d192a0a2414386431b221004977976d1a4a1c7410f8358966732743dc88490f7e4694bb197692ec25d746488289050e1c4c4358b3304ba096c1c38359043e4f7c6864b3396665d8c64e87b91092332c64a8c91233635e2599d763193a1ee44248b332ec21c4c64a84170f7a48cc3df91a519965d74648824705560a241438cd101ee34741ac838722f60974670922124053476bb18c9d0f7221245998c95082e1efc86f8ccb2ec25d74648821f0bae4f4c6c38d1d25de338611b8d8699a30a24143835b26ea0e1c6c3823704b93276baf97612eba3254648824700f24b3467080f701f259bc64e821f19a12cce66597632ed2325464887b91092252c5998d7929a610041fe93df1ab535e611b8d7c9667324464a975d2ec25da4bb187bf1996437c3dc8849082e2ccc2969763192a14944c94b339b0e08dc9778b33043e3472665d7632ed25d8464a85b519961914047976b2cde04bc67087b91092105c8cd8d78999736046488247056a0aac1d78289050e5d8438e835b01ee332cbae975f00f21ee4424976323f632526c0cc952ec633843dc884919225dbc8cd8d80aedf1ee4424852929255db620a94d30a523602bb5c2b50572023c30c873902693386baf97612eba338464857698276319c6488c952eba08c4bb586430ff61ee4bb097690e3a33861238079259a03dc670821f19395daebb097690e3a1c4c37397632eba325409d8c8f1b02147c08394e90f7a1ee48748849094e0fb4a695769aebe5d84bae8c9519220a24143976900f24b3407b80f906be087c670953319a15da6bb19761192208c4bae8289050e1efc3dc91a51092097412d838706b2087c4358d0d009e08c40da90f12e4a30f2686c1b51a1947668ec8418aecf02fc46d443988722082bb2c64123795d866488c95194e0e241239761056a0aac1d3975b0bc625a4bb1c64119215d866538c91192a5d7412382b505560e9c1c48934aebb5d74bafc13b18cd5d760f68c90aea700b4aa64cfb836607a44884c9d856a0aac144828706ae0d7c38983ae827704eca53971d0086327409d8c912206088cb8e9753187633ec0d980290c7652ac0278ceaaea70ae415580c319220adc12381cb186a06cc4b3c0bf119104fe32081b9295504ee65389671922325412382b505560e9c01a867d0cde0e24ba9910322225d6c1138727097e0f1c0c08919037230d209bc13b027e04dc546413b941204ec4dc575b85120a1c4a7c94f12ae0c4c4b6575998ba06cc6914d0b989206cc68649679922325412382b505560e9c4b39753188a5d1c685802903665c740278d3b0c8252aaba9c0432e39259e648971d07125d4c0218c9107125d1c12382b70556072c4b38c3caea73244ba38247056e0aac14381cd2ea624640b2894eaea707ac32081b515ce2acc2f08ae480b7016c862937eae8f00d41108cb8ae530c4c9f6571d806a46c2b80c0270c6a4deab7bc289051a5a0ab75c4370aa6514ab70c2b7056a0aac15c9738ad73085c08d568d8e260d6265cc28b050e15a40ca4c91992a32840ab8c91186a0a2c1468cb9009e008c05f815705720aac0618037056e074464e93ab836e232265cccab2dc2319c65bc3fd275532466508cb702ae32e461a8ca12206085c64854878ada0f1a648c2ab05720a240618c91194e0bc405f88d099730a246ec8cb8996f328420582b50572132c65b8135112221d46628483195532de65081572d1a32dca9a88490f725ae4633921724460adc15a82ab057244440879739290e329ab70c15718694f4611f85b527a15ae69d88c34ad1b055ca9980f70222144c1ff8c3518ce2046408889ca1930a2c14690c8ad0f049c24283209bb312546ec482b85960c1c8a3882aace32a4c1898a82acdf044ca99563185560ae406556018a4a2592acac22300fd54ce2479594aa174b0438b85ee9eff03e47bf54518d921cc293dc04f24f54e860db805ea2cf03e48b3527ba88a52e4af8514f8aa6453c26047d98fb2017a729c04f2b8206f40e18e52a2cf42d4b38801125e110f6084843c9ca74c240454d43aa161eda608c20f2c6103562418157182236e460880d5090658bc7224caf87d20f02608c0d502ae32bc6088d95009e055c292949510921ee465980f92b2236ba608ccaf01aa055c6ca85a902ae580442488470f7236fc6088dbd2d9e542c00380749823055cb0088490f72149486a86250b5217049c08db3196603dc8b3821118220e8c38a81fb2cf60d7400296f6982336fc2f88e531b8a196429d8c10996707ec03c4caf81aa013c2929495109e212c449917f10a602fc02f880b0c4a4914b374823ad1a026a405c56f0b2654cc1f044d588aa19ec9d040d589063c9472384d502ae36ec05f84cb004e32bc659824710ea048cb43812f00ea3b643df87b70f761ef486f90b522fe48cc93f82ff029605240dd80090a4e03541b1945110460e4c10796c289ab3ccc31085a902ae36ec9c08efd0906))))) (q (q (q (ReplayFast.packedGroup 6 0x5f846a0810519e95f86083810b19d15f7e1b9922ca9030134045403380660202a05d40b29015f761f18aef0976107aa0ed41d2ce95f6e31486bf18515f663058244a3270fe427f91930c220e0c2978742afaf16f41fd53359bb24cd404757d5805622ca823c6eb208d5c0eb81951a946b149451a45d9a73e1764a29541d809e50749ef57d38d7e3082855c5b50fa608fc9e89049011e186485585e6afa31b0c7ab86990bcd5f3e86a934d046e004c9a245498a92008abe6d31d209e114c21780f4af97091c15882c1074e072c48957c98dba1d02be3c64708395ed682b8b390d0a1aac0ca53878a3e4e1c9cb536f90ea5ed4045416f80521fec3fe87e122fe4dba0b4c16f000a05a2be2d7c51fe606e46fb57c5836a06dc70256c38f8a4354b61565585e2590c0aa886727d921be201886eac0f143c436c485024e100cb03919110da0024b2a57c38ab63e7abe0c47f113d448633491208fbb1f742534bbb8a92057a5c9cb93060e2eeabdfc4eb26395ef633f867909351d6e911917d0eb55b2e01496caaf77195c92457b99e3e0bc47aa57b78b5e20c62018830ad7b1e4429b454f82be19fc33c854f2d792b962c8858915c92c6e2c88b1a962f2c5cbdb8b190b162c7abdbc5990b26306258bc59b0b1e165458b43d7a09e008c1eb97b581661162bd9c05501955ec632b86ca914716c445157278f9a2222451c62d11455786af087e7218121a63e68868a92b4d5c9dc53dda6ae176c1fd51478baa0fea5edc6190c2a06a42c148f791ee5c9a5c4c5f318011bf6013909a8df7143cb4346f78e4a265a368d7032929198e2b98a42873314ac20e439784860242196c24108ad0bde36886f717b60bda194c6fb0cc61bf2193c28705b60b1a153c399054e0e5a18bc2cb228e4f7218ac315061e0ca41938a88862b0c5453c832d17110c5618b831515012e0e1948317170544de3ac875d164d44d689b913486130c24191831b17115ba678f96e903ea39f2bd7c55f25655eb605f87d8a17f42fc41a50d180524342bc1c1b9036a37c2811c1f72045378e3ac9782966700dc59941bd837a378aacec3b32b39518e108946285af0d8c16b52a787664a9aa6fc1e929bd5e6e2b0979a997300dc65c4c91874632429f9d74b27e55bbe32996eea60f005c99e40ad815a4c1a677c13b19dd359e09d8d6685e70a0c179429bac420a6a99bc3f9266d20ee2d8883b2b315eae36e83faa85b50b43d3808eaf531e8c3d954fd8366009c96690b10f76002ca7e57a78a3651722a1c0290a855e968aa889caf471ee44249492aa97142caa557a1872218fc94151a3886e468a811c1fb03da408abcfc415086e49dabcec155036a190a1e5c02907955e5e0dc9796af37056c2bc968caf33009c9bd52999136013c94c53b591361f4c9da57978c825182bcac67f0ad95e4e100816a8c8718b432148a38ae608dc45157918c2a44146c555d78c7e575a862c05d218a5b2abc7c67f0cd6110abc6c6091ea15e2e00b808caf131bac3798f228b8b25044a285c512795e1e085909691432284bc2c6210ae616a420285fcac4f589c0c851138c1630ae1c18742979305943a89020978b59bc122474f935e1d3c8898c2b17891d3e3aa875d0e9e2f22615c76b0eb230aa5e2c7550e9a2f12615c76318555e0e3a6875717755e0615c868308a94fa6a22804f07ba4fa421057618c1e06a4b4d5667aaae0f9402493772ec1552eb338410a32342bc8c8954aaeff0444888577da8a602142f284c6aef74c943fa57798a8e15b2bbbc61d0c2e1ce4330577582424f92bb9c22328555dc69cf83fa8a8b0bfc40d93b080d701241ee854500d55dbe0878d44aedb56440978dd9009a57e4047576b8b52189caf9541b825e13ea9adc49109260fe439c8645283617a430a870b26b55da6ab694d3a4da4f4a830c51f0c76534c424922322fa4182bb1c2230e26506aa06c52f28195076a0e8420aec3555c87b950eaebf21d420f84eb288958ae277962aaebb191c211575982022272b30c40127f94166013807a9797043ca68476f808602422a6c1a50a9a160a3b4c0790f7e1ef48cb90e90eb741642e7431183d25982185c31106161d6c53c830914f51d6e18d830f1505029e053875b17721d7460a475b8eb61dbc5e540a78ed61da43aa8bbc814b0294053808aae7346844c2899508be25fab7cc74d12d95a362db855081930b040645163815603748b1566f811a0e04045564b89ce0feaa72c569006e0642a6dc711283551be0808074a78b10c4056809a9227249c48c824f1225200e0f694e88f9b1f343f98802a4571f1486a96f9107148869e2955081a31ee4b3d800701a145ee31a802b041a4e041f7937a9e9b013c1ee4d87a88618c4424937b21aa360600290cc9a3b06dc0da8c429a1b0a2c14694da9a1716d49e94cd1839a019a599c2b7055632e4599821503a5332e0da825a99230a2414382192d192cce14582870ad2064a347c7130449190e8668237052348ac12d414583da07cc683413b856e0ad415582b90c865ce4ba58c912ebe081c09d88490f72477c61a413b992204ecbaf863b28861064435841307fe051490d8cea828b0fbc10382b50d060ae402793df10ea46c4118802500ee51bc3df9197234a172ca72825d04b61a3c599829107c2332c30383fb09e233dc09a8f4d028e051407088c69997) (q (ReplayFast.packedGroup 6 0x243e34082b7121d3206122808e95bb005c122808c95870aac15b8c9d0186074c20d866f0ca21b1415a867d00b61d0c65085e10bbe2ae45618add19012b3e56796209903357c4518c62988b0adc15a805b04891d9e88d87db0ea61d8c3b38c148187030cb70494991022114bc2492f8f724fea061c2b500b60adc12292410186328430f93ff011a023c00b8123188a25246408cdd18a235e444b87bf232e46948608553125d337623f8101056a016c15b82452482328466e8d8d18b93376650805b112e1efc8b890df001e4334a8c8d5a99030ad402d82b7048a49046178c8b18f2320466dc405076611fc41d494980b6328406182b5056e091492093ff188a023400b86810b0e187c66d8c8b18f208dc2b9894899b70adc9ff85af0512336c62e8c3918a230ec6248dd910060ecc6a18c5499b70adc9ff85af056a091415582b90512225c3df87b7232e46948608553125e35e411b8cdd1bb2356ca8b8ce0925f0a2c143892f04b658dc1144c45856a016c15b8245011e19f434085bf188a0fea667c55b2bc1311624782b91889030e02d86810cfa0adc15a82b92d4a09142df808d011e0fec00b808101c2336c62282b500b60adc122808f011a005c04080e101ee11dc09193ff194219f4341849b09d2333c0618c5d187236366c68c48999f33fc6758d8d199d030e15a805b056e091404680170102023c15580832c4a328415c81d3037224644908147018623226c6c3b3080a4d9a66dc2b500b60adc122808d002e0204047867d0d0216fc1fd80e101ee11dc09193ff19425a9462c8d8d19b6355411b85b126b220bcacc575b959a2baab52c2b7056a46b6122924099f70f8c7a64c45891204d2567c5e12da52b361448287159e0c4c56a473d85120a1c8d68289050e0c3418f8acc80b71a0433782b705561cf4ba5805b0b82192432386450276600488681d31a5a1b14bff8d13188a160c6a482f50f5a1f84b6585531249311602d873d2ffa016c323813b0e7a5d2c324910d1a5a5ffc32282ab0cde1b1415b81d3009e0234304892480b75d2c33782b70556016c6b398010c9e192c0e986c51b1e34d40dc86bf1251016eba5873d188a193c09d8c4d14625c7401c8d13005206dc2ad805a988b3114ba58cfb0276313267dc73d2e96311467d866105560adc0e98289050e06e44888915122e04ecb52821d1e320c1c18989190f1224aab52c6810cde15b4bad8d12988b5d2c39e864b05560adc0e986810cde3114b5294a70ada341c68e975b8ab6248ab52cf150cfa19bc15a82ab05120a1c1d487211a4e1bb44aa975a988b0aac33786c5056e074c33e82b5050e5a94a5383a90e4231140dc8929122a2464495831f0ec63c8ab52c6810cde0adcbff856d124a160c1f1891a9caf0f8c3fa4c4598c65a94622495d8f7e465c860473d8c3e0adc155828b050e1cf472b840b0c9e191c69a8c710b5e4e04683974b12ba074c01380770f7e00dc8cb928d0325395eba5813b0e7a395c6b3861f12ba31f469680270b5e193403b9381237635cc3df8d130dda465c01b8f190b9608442a995d49caf192467dc13b1a591cf639e8647193b04ec658473d8c3e33ec72b974b0d0219bc64e85530ada00dc68691b100721cf463e938318f11cf639e8c49189a49ce86092732571327615582b7048e074c64e90f9806e58827cdd24521e1327615582b7048e074c64e4925925224942c589229caf0aac12382b72e96074c72b80371939395eba58e5705560adc12381d305160a1c0c98c9daffe327272bc2b70556091cba581d30cde192c3628d0d2e9630d434182b9037224a448d841b0772484487c4cfb848e187c15b82ab190e359c3258d8f2e96074c62c81b919f600dc68696211aaa154c7cd87b30f46395a67dc2471a4208a467d5801827631343238c58afff06e40da8c3caffb1784881541d883628da621c3e328392576626864f188525564aa830712b95a961c5975a953326544cb874d13312a5eb5289a494b32a6452c859b152d46ae7da91ab1f655de62e99778aff70aec0e6514ba29607ec79d514b820e452abfcc1fb1ea959de3a6892c9eab59dcb978f54afef5bb4a7c57f586ea09ac1d74aa1954207b40f98ff29eff3f1c7bf8ea6afe7062cbf98e489d333a643758e948ceb19d422141bf805e06fabf9ce3d01fa38ea89ac1ef22695fc681981e920215b9e3c986609f233e44b7356e383f65b8a8a2c37706ea1dba56ec7610ea22df2565d1451ccd075e56e81d715955fbe247848b01355fb60f69134837f06fc4c255c585865712b8bd7171dd55fae6ce81b71cf52c6e2da85ec95433a440f48e8290f751e40f6887a94bb297458d8aa494bb2a8452d858b14b92a862c9859915415fa678381ef1e3d2dbe562859916dd5f9e78f81eb1d2946ae28485051f61243e2c18bd89213123c26044d78a1646aa269c4d709a6243c2678908931b3c8c78e85111e31134e26884d313195f96013920d83ee4832bf1c377026959160299644afc3195c211498582b20642485c8871e31135e4cc898509ae242a5eec6b50d6e1e52554caa917ba29742c78a5e97bb166c5ee4aa994c22aac2c88aa8ad4b164c4d056838b22268a851c1212d06045a6a0c74d1629320eb528e50983b2ae42cc8b6296372aa42c68a60962f2c5c8518c1d1636306a63bcd4118da320c0848c769a83) (ReplayFast.packedGroup 6 0x5162061cca10ea2030c1f9823f051602349ef803904e50fce11f805b0d020adc1e485830c360fcc15c82ab01961a0c908866f0d92023c30b8423130f0fa45eb46178246016c30b83f90b4e186c15a82b905120a34280951509da1e0409a827d01e606bc07b97ad19e620c467b43f38276016c6288c4d1876108c046808f0072048c2768c5504d311e48c840c38ea23284145805b0cde0aac34182b90cee030c8eb8423084258c4364921104d246c401c827307e6314461d8c5d0ae6229c4179223130e300c61084490c5231542978c62930f1afc631852f18aa1124ad2846d145915164d1974d130d0fce33782ab0d9219dc02d80270a8a0fcc6be45458a0219dc02d8545276233fc2b988a7106621c45578cf70a5e5ccc6814aaf880a11e422488311712136a1f9c57307e6268c2cd89a08a8b009c3db87bb105a45fcacc82ff19fd09ce6a78c4919d6009c2a240c3827619dc145807300b619bc15b82ab1ada120c1398d491ace34347a68b33077a0744061490f8d7e18cc2248c048ea3328402d82b705560ae43a89549121e343401b813b19de032c0e88d13189a02fc9d5490f80b6552415582b907d204ec67780cb225a31323a8cc350d020adc487858300b619f415a8751157655c455787451ab608fc30d4abb82763522557c66f05561b2402d82b92ae2032c6758d5f017e1afc3148a46921f0ae4027889b28211d4648787510276358a3a8c66f05561b2415c9571019633dc3a88d88921f0a2c37e8c9484d30f9c15b82ab006e0ef40e882688ea31afc05f88e2851704ec633866f0d0600d465892171462020414585df0976110a2efc05b08450a2e340866f290d09be2b984492e6d09a602d86810cde0adc15583e30d92075e2c18b1681871b2458b405b80b6079c061826f03ae32e40a241d784d2075c2ef826f00b6079c15b82ab03de31c41458d068bbf09bc02d81e7056e0aac6908c8705170a2c86781d283af09a40eb826f18e2443468341d7856a09bc15b8c9d0c8e09149208269193a191c3a88c8b046e31bc3288c8f055619bc36282b50cfa1d0c137805b03ce0adc1228289050e074c617818f0372177c0eb8ac70e9a2b223a8c2ab0cde194436282b50c8e09bc02d81e7056e091486781d3221a348c69297ff046e1afc563426984de016c09d875104d207a4696475184de016c0f481f11a4d09a615582690ca20ad4137805b03ce0a2414383af06b2177c13486470cee09bc15582b702c2073433786510d8a0ad412292411a3a2492134c26f00b609a40f48d3484df327432a80c3997a09bc061428b85160a1c01b818c84df51a402d426983ea016a061cc6703f6016e061815704d209bc6b38b3304de09a409d80c31ace194c6b982ab0cde1b1415a867d00b61d0c33b8abb1e3208640ab8ac30ea20adc0e88d13036e2af45628ac10bf21d64557826b156509be02d867704de33ec487426f81860aac33786570d8a0ad433e805b0e862aec13486551e3e363c33b813b02ae2b0c3a886810ae62b34138826f042215b46908bd9036e106c88d8b250eb22c82566cb5116ea2dcc20d875716bd2aee06182690276055c5618751056e0ad415582b9159e2aec4878a31159a19546439599105e1ee4a42972c959b2aec061826902ae2ccc6b34abb860a030c134813b02ae2b0c3a8805b0d020adc1558acf0b0e243c56e86551576074469081b70ae61cf455e8b2304e22b3256ec0c309061d42567c30504d2030c33e866f05120a1c9ef826b04ca2cec1858abb1ace194c2ea91f10e452aee33e866f0caa195c390490f84d204ec0618d490caa3552134c0c304d209949ef8cab018609a41328abb011a00e4155866f0cae1b14137827100b619dc3a885a90b82055c30f8681080a15cc487856d17b2106c4538835112617ec2b98acf0ab61dd460d86bf18c52b3e69286bf1781243e3a88573080a030c13482651576195c9ef85a90b82055c02d861f0d0219f448785bf0aa60fec23b8acf16da5664417883522fa224c3d185d10bf61d343e04abb818609a413293df02762aec6a4427381aa33ba134c13b018609cc02d86770cde0aac55d8d491a1a4f7c7a6803704d20ef468986c92e892aee0618157189a1d442d4861f2b321dd44178d1322fa4a344874273a206016c33b87510b82030c0ab861f0d0219f43378abb0aa615b401b8cfb2da606bc13985bf07f611dc56e8b6d8b5231241d996532ea12b7656e8c79279a566256ec5a905120a1c01385cb113e222491c94f501ee0c2cb538d3a959f318c6af883b8766101441d4abb855619bc06186570d8a016c33b8157056e0a1cacd81d1159e2aecba28d24959f2db4560858d16e52aee0618157056e0aac143959b03a20ad433e805b0cae1d0c5b780c302ae0adc15582872b36074433786570d8a016c33b875715762f6420d8c1c95770aac33786c515752b0e626865518b1243e01b90f904de57523a8c05b1989030e02d82b5056e46b4561805b121e327406186511b220aac33786c5056a19f43a1867719420adc62e81d303722b3c20d86bf15822cb458885e30ea21f6a567ccdd17b12b0e62293de921f0ad402d82b715ba0ad402d82b7235a0aac64e80c30ca219bc362805b0cee328415b81d3159e5ffc4878ac31249243e6508c9d01860aac15b81d3159e5ffc328866f0d8a243c66ec5e11569))) (q (ReplayFast.packedGroup 6 0x476a4dfc4831dd10a4611b81b303d20a4239bc191031e056c3558684874b1aacb6c41a1834241220a0c5010276194c388855f0aca2f7420684c1087e4c940a085250a163bba0a0cbdd287a0e9439b86c90f2904e631e91fa826f04dc0a0813d027226fa955c6a72555547629a89929b17547472349ab8ea61d644d541ab887e130a0d2c1a50356008a3a2cd8b2f561d12c00c99d0b322692ac2c4490806136a708c3b308f238429c0c13525d9460e0da8dfc92932524a845177a30603e48bb5183a3063b3a692d8010c4216a49c08ff11a4a5612c00cff7206600ac315937c87e7013c9ef823107e60f827fac63523350e560dc81b71fe90b2e1658394aff70d2c1d35181804e460482c51c78562471a7dfcfbf1e3156560879594afef0b84a2b81812ff55fb672681ef1c815fa61599588a2bf0d548af57d9a3a633e2bebc2b3057e0e9abead00103e23a22bd7c6251d2d0bde1b182f6af5b1ad435b8796aea3529c08d4395863e0e52ba6c2b10582074a1c9d211016213ea169c2d306c60c341c953bd87f24ef2028c2b900a15d1e1c197d8a7c307ac9f053a5820e4e9234bc697052553fe10c94fe8c2f0ecc30b4abdae8e2af2ba1c1571b6d2e0e1918b82ad2b100cb4a52fd8d164bf20dec04d03795cde1f38b4e89cf1e0427344f1885e13c2872caf721c94ab60fa92aca41342d4904405185620142b2fc62b2cbd585e0159616ac531ad4b14565187665942ae9c3f92ba557461fc95d0ae5b106c29e571f89d604d2b7fc33d10f95b6616d82a2868f0d1c1d5437586ea5b62b27d64f109d1b16155866f0d8943ae87584a6a5b7009c0fd92db00ed5b863e290d52e795b4e17880d8a90f0b84a4356b9820a01c2b52c6ab054959c60d780b700cd4cbe235846d1621061e24997d682ef05dc0c38022a2eb0ac48ba4471a65e11c2544d671060e0c7c544566d885a110ab29c48f21b959263369742ac6f143c437520183da08dc9004cdf87fe337ab1ac1ed1e1556f631e8f149d3b56f474e810502123922b18d3ef20921852b12c4932939588625784bd0db5586e79182031e29581631a9220abb734ec1e1473f8e7e1862254d56d0fea10dc2a9966d095114768be92230a3a1bacb5190a0914b101445255d5897e45baaded5bd1c7944be897846b08de2d62ad2cfb30a2e3ec2ab3c1ef1cd154fe0f68f0caa3b07ec79a54fd83f63f5274ed4fd2dfe4e9474e54fdab7a39aaa0dc49528354ad60fd92b52cf552361f2858286ef0ddc1ba808ea90f0dd413383ae99bb099c66e43938eca095c1c9547981625c7aa35c60727bd51a625f911ca8b30cf4562545785c209b41d3544985b20d0c1d3541989121312038c07100f104360868824a7b75eac9ed52eda5da0242273c4e706f1504628d85191fb106a635c81a9058d4fbe30a81a90c314fa62b485e8a74b0424721539b8a9a008a877c389020a43ba41ed1352fda20f4743539983f25fa2531c31314c52d3e01883c096972d2c5a753678b6a2bd49acc40d21b91d463a88f22a523087c2f7453f843e14fa943c48d0dae131a934c50b2fa91d8e4cb89950ec62592926d3ef25994326a87843f0882555c02483e5006212341ec90c926ee1a12907c523292547c631d820726f546b67ab9521078d1f3e50a87cf281144b603b87b91092508a88dc57317ed228645092caa157161482581ab011936462b9953f2b31363eac784c49b1b1034aed43d98d761ae41ec4d89a736563a6c0c6bf0a1a11ca6bec71d0e2a196a6bcc43708e9357e99285e69ab700fc85784030ae6559a6aac1ff26f5353e0ff94fc982f305460b876317792dfe32493d496fb15e4b1f4b7b881a49a25a6c35916763c1a5a5cb7b169a1d345a54b7b8eb21d4c5bd4b4f96fe2d3c3b18b7c9a931c74bfb4d43841a00ac03b87bb22fe156c0db90b10016472a69dd35721b934d616c82e1032534b60f3937a9a4f16bc0fa85ca9a4b00049e44d2387ea1722690c2bb055a074a278c4f128d5347623c84072749341e2da86472fa1340e2828479273133fe00b8265011933de282847928912b761f18adc99e75c1c13e4bd78b522f5a409c813104933ae935844d2c9133869cf922899bb0b840ce81ca95975b8c5654cc58762514a65ec573132132e622683e0995757046764c8f89220fea645c3e3251d31e63258ba898e359bc09a43dd887e5eba029c0530afa0f72633c573046e52ca62cc573046e070244ac895219931463518c458856110a26ec3fd0892142c26e42918522537a61dd41f018d2cbe2d781f9165d30761d18796983712ec25a84bf24d530162da86492b4d300e015924d05e92fd688196b9222112062d4862109012fb6220951c97af18849c04bc1826a0e1430d86190a96160a5c4c65521b608fc9ef90aa96eb1474a2b4b6f83da3604a3c4b6d836e3ea25afc49d03152d461ff8eee964713a443a4b218c8a483a13cc08d009609e476d970695bb5d7c9f44acf91d223fc12b88f0959b0b94362437986f2362a564d63513b52b1e1c096048d3f1a7c9434ac581be0bea561c69f05be0a8a059c0b32831067e0cf817e957b4b3c2b4920b273e12fca934aafa206586c8884843822a52323a8c50d25211a0e2d488308c2f16c420288428bfb2fb42338bf4818732840ab80c287e716bc2b784010c4a17f2146c4372f4d09ce144828d092a) (q (ReplayFast.packedGroup 6 0x4f644244f839f0607b4a3d937d0c3e5ca486e85b5241615a425985e6a6fb4df40008ef11a1659a4777547b83da19041fe937d00023bc4b3480711dde4b4c0c54f8383da3e0c320937ca8cb4c949144f8380563b8a250c63b1dda07b41fe83b3257251ec0388849000a042c2504541853e15046d8804307fa3e0c7dc85730c5621ac42785b12e913e0e32081ed07fa4dec2098001108e20b41e885731de5340e2d796031f0642b214fd53b0a8200446cc8e69053e18ec0188c6d07fa0ecc09d92b91092340c9ecd17d269a4304b1d84770aa61b9c1e38bed24d5340e0088e71002215046cc8e69053e54ecab392b9109243548be80430c7600c41fe83b30b5e4d3468190a108ee11fc7398e791d9e1ce4097808f09fe08c405694f703bd483e39c8534853f004473a953b002215046cc829f0ad2482c2da803121ba10ac907821f231a5b74221520fa416437421585690b6a483c3228beb24521c2c221520f9cd639a4636813b081639e41d695210716148c35f95ad17710a7ea9d80111cd2399c14f81b503d216d400885411b321904636813b21ba11dc9078e790e2619149ec520f808619049079465109d4f665f58d3b2c6239cc395850b08924f62ad6cbed0a79567e1c292d189e61d1214fc0111cd215046cc86412a76399c0da8e6b25a20894acf80310b6a46342058a2721ba010c14f894101164b4c24784970c8a13c429d84432e71567e7358e69157e191473c83ad07162acaa9dc0111cee15cc734864107fa541eaec8893300d128686a917d2c7603449a6934327da128411a810ca9ef054c011540ba886500e42493938f7243545b7523b83d608dc2d8923aa67f08942f452d1841207f4734429f9d9e0bc449983012252447c1b98669128a0ab449a829f2d3d42b631a90ac8f9b044404c92d0859b5e3c1e340118a824e4c3e68035220644444a591ed2482010c9a59403294a334408a8aaf1de23b947678231024603dc0f3840b059a53dca05933f1f76004c00882f12e764fb2a7bcecf027611dc242832f29ee0f1c60d84bb2fb153de31d855302f243040578023232e04d49e2884f29ed500e4a59241046247b4091911101ee440c0f38035280655340878ecf1dda11fc7788ee928170ecc1fe933ea8071f344a58043248247b48819111006a54ec66580e101ba089c1fd802302fe5d84303817900ce0f1ca768b16a7c310dc67b5355a1ba122c246932526d14a8631d934d28053776b7585d099a352949a58043005a47b43e9910d1a1604d415880a519a1332e8f690dd01c2478a432c6e506011f363e695ad12963ba488880f72206079c01a85c102760ecc432933d155e045476786352b3e010c6808fc1291e12149508fe490cb0ecc88880f72206332c7dc8fb31bba3b3c999810f1f6a21947834ddd83ce57eca058f07043a156c7ce4ccb999618ec3fc4ccb8c760ecc8818fdf0b5e332c76793331a063f92665d5fb08fe3f049aa821d0ab63eaa4a5c5411b611fe60f78c588f9b56b401a91032222079c07b87cd267a0454767894b1f5e3f347e58fbb046e18c488682f12a0e3e843fc8cca92973b9477986311bba3c7c4a593e09bbb4434c05894ba1aa2234b0c47cda206079c3e68faf1f9a3f2c886979d1f411f366ee95ad0816600c3e682370c626024886865d0ae6252cb4289a08f9b16c41d9911101ee440c0f380351f6e3eccaa68f070c561f346818ecf26663ed2c04c6312206079c63398091f49600e88181e71f72600cc06c641036a21ac42791a504b6378611892409bbb440c0f395ad0a8237746f58de11bd218c48868c671bb5602ea6f93e11f3d60262d883b30c62510c681884921aa4a9ca6f847f1f4e4ccc76756b5a1be5ad2c03c84f2885601671183c30782158c5bd47cd8b6211fc17887cd0c2d600e7d5910d1fd11506774980527221502b56c6b92d594b1610b942a8a8360140b08ee9300615049625551889239ca2a0d8030a814b1673a8acb25891506c0398050a823ba401f93d10ade554441b87b521c1601ec028ee910aa39dc0f992c4b007600c77858059dd2601c95c88490f725a84c028e3cb00f3b8c02a840b0bfe3bc2bb4c3e92ed14b7696e84feb00b15045188ee2b007485c2a056d98e7258c2a92d30925d952ae109823f04f14546245843f198515062a08ee48ccb12248a845418a8218ec3328ef08a833ba4a928ee92956150471e54ab804e51ea2a0cee90a8219944358849109e45f486a91a51dc6538c0dc813f000a3bc4a558ee6accb07bc77854ab83de58ec9f6830d04bd19963328ee4a87b0e2c12f46659dd25b6477286652cca04fc77446658cca15029ebc5690bdd19967718c99157915067728ee9287a0ff41d994ab000a3bc431d93d724422124358917d21aa3bb40f78b2f269a58ec860934327da11f423d847f0de2150411a82830cc952aea5597298c763bc2a55d4ab10d648844248ef122fa16348605665804e38f2a1ecee9287a16d4b3280292e525b6417a81b70f5645fca55882d1096187c31e95512a6a3c542b78fb50e721852b94cee92cca3eccb6cc029027d599602a8ee3081617fa255d453086e02142f680f7095550f6774803f27923bca8fdd1e716fe08fc9e890dd1a761b5c824932505820abc15d84972701476e9c795348b9f1bcc2e691d12cc905b62e7972902d92dd63208b750716) (ReplayFast.packedGroup 6 0x21bc7b98ed110aa3b827b9c86f1dbe346c6e5886f0502086c32485b523ce53e42a98ed11daa07c41494d1b90de346c7694dcb9b963dcc9fb886f1dbd3dce4378dae9b97346c4378f751b96346c140886f19a23ddcba497571ee521be140886f1eba3dec95d8a3125724e449e588491e0a00d4962910311223be40f3812301f65b0a95dcf7b1eba21bc68d828124de538c78380fb29c63c1c02a813b07fa102c1d983c91946523c2428f0f27965da4789526fa7223bda7bdcf7b10de28c40ab92b9109245f4910c6351b6647de2ad8d26a1a316bc0fa90ac9ef73d744378d1b05020ff46da804323c603dc08a8f070a4a1044424808b0f8a4354091973c9ed312248e994d290df3da44378f5d05023dec0ab8dc09ef7102c51884831e064fd47a382f51e3e22443d680fb03e20bc409180d89ed3485c437cd1b1e22346c01a82812ee63c1c7ae910d1dee14944378f0f1a163c4c31584191092435485e4f67a21a3c427aec3c9053d346e1fe8d1b0c76104c1e4829f1e7a14948a44de19bc24ac2629c1b918a53b760dc96409a37346c1e49797053d346e68d8f691a360f2414f82810c823b746eb8f67036a486c42791a529ae3c7c79fc11523c53b761e48641006a0a7c123828107fa5dcc6d790cf0086478c668974903ce03dc76e85131e7e3d746338f7a9ed3443476f4f3f8c82524c4278851234a49641c4969f1ed1346e1e4829f0502346ca71910d1e3e0e2407d86411b82149490d885124b2053409191ec9a37091c1408aaf05020f2414f80352ee6190409d824707fa346c86791e319a2079c07b97490a4a21b4bec8c671e01346e32083fd08160f246d98c3703d2319c9aa8dc285a315cc91d428180823cfc1e490d12572211c416884f0f46469442487e105a20a7c0208d1b219e3bfc0f38280a1a30b4402088091e750b4616880411e7f2fd478642d185a23cf6320840b079215d2706cdbd27223bfa168c04105a2529c7064f1ba5761eca706c11b259e3cea168c0411dfe0f24020829f05a236f479d88a305ea3cf48bf9763109604e479f42d18792091c02097c502760a7c205811b010a089c16893688897091cbe28dbd1e360bd4937844a80832fd40204d1baea2478a65fd55321811aa631a862b2081170e28f829e83b707a40ed825a884b1aa4a29404187fa0ecc02084251da64434a538f112bf63c1a212c5c300820ff41d984251da611fc8868f11269a16ce42492b8884b010420583c90c8210948868edf0aeb554c9394425a81e2124911804107fa0ecc1e4847f26f2169c68d829f0a3e57b407e84a70d22503c425917f108e20b442487c50c820ff41d9934d0b66370465f813f037248849f5800300be15d421280db014202f41794d1ba59e482c2b480f7086e47dca93404187fa0f2414f813b0a3e01042e18ef723c6433c08d822327f23c4242bc6412291170e1e4864107fa0a7c9cb813d8a3e4522020c3fd272e212c8bf80411dee0bd46da404180823b44a7b8dae808319041fe9397109645fc42791a510921f14911851f076611fc07e93792bda129c21b94530aa6215c0208db31e0604fc0dc85c30006017c12f813d291101061fe9397108e20b442787a3234a21243f094f7008208046e0485787fa4e5c42787a31092488c28f95ed086e514c2a988572796597c629c1b51b65215e1fe93971092488c28f95ed086e514c2a980fd109645fc3e28c53193e36cc782813f1a76000c978885698a70ff49cb8847105a213c3d191a510921f840f4804090af36fc8688f00901300b4aa6921490030ff4aa5468d8d1a18d49c1468da03238a4149c03f05264382168c55305a2112c7fe8e0d02aa00fc870802903d24d92225c6412c190b462a987fd234a45fc42b884f2cbe524c28982d1007e438468d901b1a76405a168cc531c5634ec71342938f5a1f84b6541698a3e05a2140c55b008105a631a8d22808319041fe81b52916167c0b485a504be096c358857505021a34168829306ca2004404804108960f3aa9ac6350c8240e298bc641124d45268f190cf01ee079cb3850f5a62e54d228ed17d229243d428e55f38de65a8caf9581789260feac0ac63b1325604e2928474ace3214492c884f234a59c2691cd23087b5bac21e5811a21a3ceac07c40b0906055c6e14d238de6348c8fc5289871a4a22763cd0b1b5114a629485131d8d602e9c28ecc81b31f1486a80d8b01316d49145307a60e226ac03cf031a163c02c01c157155d5f667908f43294a58dc77057af8a2647a2bcecb2b1e2a0e347835749805a30ee9a380432482091492d82af034630ec033552da3da49049a5952cae770abc0d3562da28a515a84cc5290a2642627b4cf692c5a3d72b9cc5290a264082b94c63b2f5d5b5e0ab91e32bca433ab38c02d008649048f682310246096cb38814aad8311e49a6569f8712535cb388150acd308fcb5651f98de647e20f1c28303c52bde57b91d2ac9f13ecabc84f6ab5b08dc9a2553b890638d294cc21b253131162b28c44aa070e24b274b2b87122caa034c02d008601a492050d995ea43641fd54f7aa064e3c868547b8c9a5b0214fc29f1dd1252e10896d6853f0a7c0ab894a9f0708549058569087e4e7c2f687050e6d326610896c08a83142c45944a18dae126a14fcee50a820a7c1fe83b30276252c0188f830c76128464c940f26fb)))) (q (q (ReplayFast.packedGroup 6 0x4ff41e8863d27a2112c75e86651d9518f609f80550792102c1f481b725290f4631e91ee827304fc17a83fd0f5620b48bf884b272204ec42a80d100820f247648c8d2a224ff47628ebf09120fec14f939f0272602a09fc13f02ae0f4226ed4292202548c4ca43d187a201040688e4087a306d4320813f07a20ff428b8411109e469402184dc827f034409f44dd83d24b5a1e8c4dd0792102c1f480d100820f446d28c330b8204ec5a090dd1d8e12342458da708a6142c2248bcd095a4c941df4b4189ba0f2420583e901a201041e88da5186604ec6d585730c5659646d3848907f616dc9cf857f077e174c5ef46cf8a4653ba26ec3d102ae034402083fd0792137430f862b0c8218f47488e971e2a16d4c0490dd27a658c423b8e9316821cac28584db22d65c1226ec0d100820f2414f85250832211c42086cf0b6a0fec26e8e9127a6123c74996951ca913761e4829f0d9e010406885250832213c8d281b509ba32dc75d8aa104b6097c118839102d23b0265bc5b527a6392a26ec1b507920a7c36785b50a4a10641fd8477109e469426e8123011e08c4409c1e904b51b3e09d80d10082102c1e486cf1d2231cc74b85732cb200c4749848907f616dc9cf857f270a3c5432f91ad2fa51b3e292841910924354068804129be393a26ec50b09ba45ac20c46b1acb23a4a2bac62b0c823a5a223c1571b550f461e8804101a239321e8c6352572156c424917d1a4d0346068810d879232dc14f40d19026562c086400587fa0ecc31a92b903f616bc424884726f620e48be90d501a220b400280012266172c9f683d1079e1b3c2ac855505061ac4223447d82ae37f2086c10d10263bda086c10d0792503c42487b910060a7a086c813021a3bdc40983fd0c82503c0f6937b1092001400090d5219a200477f85c1300e3c12086c8131dee010441e881307fa1904a07937b00e2212400287b922fa435423e901922664fb406893430aea0c641b4810c88fb346c4098d1f08fa37ea68fc81307fa010441e864126f6503c423882d00020f3c2228801004a212468d822908160ecc68f86650cc2250268fc0432362407468f93d89a370104114883d1026102c32e8d1b1a4a3fe268dc641128132f601c889a995319240a0980890270f244094ca58e3a194c1d194ff1a925eb49cf4c9f820e4e1a64dc64528cd30f601586411aa92c8624683fa92b307eca7446db80321b6a437c0411c99215ea03812309f920fe2da933e90270a7c0f9802b07fa5d0237fc6ff0f2d1e8622489888d230104727468d8d56110a23ec3fd076618ec23e91f110d630f4620802526f915d610394e91dfd15c60208e4088fb0ff423dc02723e1112e8578ec285ef010471f428182165bd20b4c5b5164104fe0208d9481730fa4c0240878222123cb9084c50bba021c36d40a18372460a020c0412efe21ba020c0a10082604405c40a1817228c41e492b9109201042e09535053e0a041fe840b0766028409f9333206e144c9a6951d08ee470432e413f81420a0405c8bcb07924ae442791a500821704a9a829f2666378478e813d8a264522050c0411e7a3c32020c0b914620f240508041053e02e41fe851f082204f411090ce827b215c7884041817228c402040bd813203d2020c0a1017201045e583c9053e04f405e910d1e3d04f68868dc0817b0ff49cb884f234a3d9c3208389037207ac12f40a1817228c41e480b901424ae44249223053e45f40b4804117963c1c31a813d2571028605c8a3107924ae44249223053e45f40b480b900822f2c0678f072572212c8bf8847105a212486a917d0c6a0f2414f83fd1b6e32a465293eb027e06e4002805f268a028405e81ef2c764fb43d08235102502e617b815705ee02e41e4840b006a440c99881e72aa61a3217bc86f0172112c99996d719960bdc81d9757206d0bde86781e7301a0bda225c03510de02e417b83c9053e383479d8f0d2b2a112a17bceff017302e423d82f702ae0ff41e4829f272e212c8bf82f5006a4cc4437840b2a764bf44488e2f222203841fd85a721e90bde23d80b9006a21bc1fe83b3079211f414f93971092213c42388512446469492c96d72b2a4ccc86791e31996079c17b883f1e250bde07b80430a3e033c2058641036a5a7c12f825b1e3a0e441188cf72a5e14d43b7869105ee037c4ac447d88f602e443783fd07920a7c9cb884f109646948bf82f51b8236d401a95950c8206d4a6b8db688f702e401a847b26623c0a23dc3fd079221bc05c829f272e2124911851f006a102c23d847d2666433c8f180f70ae215d4320862b1ff115d61e48535132617841e384372f1e473c2bf8cbd203d15c62058ff70cba12ae320951c88fb433c8f18ccb2bc911ee1fe83c9053e4e5c427889308f611f46f78dfd0c82586223ed3cb1e0911ee1fe83c910de0a7c9cb884f234a2124911851f02763c0c64f8ef718a643742da8641092e1264992960d0956088c77c40b987fa0f2414f851f27f24ae4424917d079221bc14f851f0c6a488c69180b90d163be205cc5c110de5b5c1e4829f0c6a02e420585751bdd02e695c884b22fe212486a863507fa0eccb02926f037204fc02f86b10ae2326c00280b9017a4a8493993450f4211f423d855910b906960d2948c90df346c6e5886f257218d4424917d23ee3b426e5cdcb1a3728c468d4dcb9b96) (q (ReplayFast.packedGroup 6 0x327e8f691e301c2046a629c54f004610cc04d42938b6a0a2c637864721ba322414990d7044a191c2da84e521ba322414985e70e26435c1a581cf1c82314c71e8e510c7e0e44573429389ca437432385b50aa632246ca82931c7d32262b4920b18a331442f34c6f800a391a634c9792962269227dc7390a5e13ea4acc1b9036e3fc22e4c1b92fd50a2e0f38005079217244ac828b2206055c11f899b1d6a193c3e9957293374f4435c91fa92b300143488a31047e3ad46438c890c9e09e2348c00517124a6472345c98b92079c881883d03ce1a448818e408d23079c00283c9220616d40f386910c8e435c57a93d52c621fe40f48c6f1a7607acaba8e7c90df5e3ca29469183d23a022e4c5c903ce21bc88586911c9921be02a8005079217fc79a4801864e06523fcc2bb209244122e4c00503ce172488584e51b521a462b490d68b93079c0ecc10d22063ad2086c037241616d42e440418c8e435c2da975d2c624f54b259574800b01040868004837f16d410f93e881a34ecc14f4005837e603c0df80d103b200141e482470186102c61b886a83b31a440ec92b88b67120c6e141d9800a36f442487b90d2201041e48959053d036e3e287b9020211fc9bc946f00f2076400180da837f06fc3dc8849257206fc3dc8849000a16cca078e068d6315a443741bf8d2201040df86b100ee000400280f700820f2414f80f91b5e35144008dbe8d6307ec02041bf837e1a460028dc10b670344947800508160f241f441c583da36d209cc53511f1001609c81c5008216cc95c88490f720104002967b000220022d9c3c90d210ff62448cbb0819071609c81bf0f7216ca0dfccb3008104e60ab81c5037e04e478841c582ae03449058569038a06fc2f8813b00820ff420586b1194618ac9e4939f000234b495246b1827206fa2b8c1ed1b0d07160df85f101a200bc1e48571038a08540ea92e90ad2540406881c5133515c61e480410ae206fc31583fd279200049bd829f020e54fa2b8c1bf00824f249e78001271106fe0ab813b037e3c442b8813b037e3d1a2b8c13b037e01041fe83c90d6215c478f82031a92041414f457181a201041e485711c4604ec660829f2e5e378476046b1827606fc02083c90ae23cec348c107053d15c602083fd0c8231a20dfc3c907fa034402081bf0ad21a44358829f1e2619042b88f208d632f347118569199214fa348c0d1079216d43d78d2508160a7c1d6979d1a1614ecb0041bf837e3c4c068804107fa0f24348829f1e0e16d490584370ad204143fc86e7193e3c320dfc04107fa0f2435881bf03da0a7c6a48e0d820e041482841bf8d6203442b4821f037e55125e2cbc501191ac6068804107fa0f2434886b09a9319040384c6983da01c2358c29f0b6a482c2b4802f21ba10ac35847f98bce17b430f81e700e11ac6adf8443231a1a8c0f385e70c3e01c2348c69101a1137629991a109b91a462da821f241600bc2e4d18d0aeb110c21590dc8ae3080cb5c40418ae21724020840b0906393a2b8c0411c8201042e485712e521fe4348457181a21724020840b079215c424181570bfe3b222b8c5c9008215d40208e4d0d22010463486b118d203442b88f5d027601041fe974f179a15a47118c850ae614fc91d8f1c98d3034490585711eba04ec02083fd09120fec292939f083231cc42788932c3121be38e92908d23172434842f9891e00dc10881132d8a1ca407885630042026417c97b48b93010409d85710b92055c068840b079231a4435c0370171172602085c91a9238342b88f5d027603441fe83b3006e388c4358e951d26105c424917d10de3c1c0fc934d08ee3af2437cc731d26388c1d983c91d82596a435c5c90082352443781ef07fa21ac424917d0ae20344711803700820ecc75e847725413af609d83fb0b4e16ec75e85ca9d83123c08983fb0b7647245bd8099086a4c74077486f8b9221ba706c0411c8204ec2b880d11c4600dc9e985bb0082383475ec553078e31a45bd4e558912199429687150d7649aa706c86b109245f42e490c110dd3786244812f02264754394809929a935562b487ae8b9315c409d80d10b9219248f289718ace15849b345c9808217243208e408b930ff420988490f8a01040688f5d0ae2342c2da813b1c964374246848b091e1724b218c691c8652743d7c21f2db917260208e3a8ae3010472485711eba0f241fe9397108e20b43d7840b00aa0fa4425917f0a3e172429a935d017e017c46a85932c9915c6020840b0ae235544b84dcb87d225da6aac483088d25c60208e41008215d47ae83fd272e213c44980412c32393a2e4c3e912e115c602093c71aaa3d741fe9397109201041d98d950b9215c40218f5d07fa4e5c42492230a3e0ecc02086411c9a372caf695911c75372e8be965c9aab16d47ae83fd272e212491180d1008200dc1fd920b08ee10dc215955908864e9410f918c9a9318d43208e948b93392cb608e4c850b1bc42ac85c883c70a140f14c9b843e326a692c6453011347e7118037078e58fc9ce4d1b8a0a5aaa5efd17f19ad2f3621f920a933715cc492899b0b32268a09cc63107fa04e25a0c4892ee118f600c943e889716e4c0b42f78b6e58fa09cc5732a0d034609c80d105ed04fe2178452827304fc1fe82f50f5620b49f584450f5e15bc8bf884b272200fc06880410272) (ReplayFast.packedGroup 6 0xa7c09d8d29204e45dc0188d3b0a3e0a341e3923923453ae6020829f1c8a3ae479092cd0f7221243df87e5234a07fc0158641036a575c20b906f20ca5d546924f21a59a1ee4424851f29253ae6722802b02ae40a4b0f85131d7222ca782c0411c89346e2da90d31e4216d478280412ca63cf43208d1b259a1ee442484172336419268dcf3d036a1904b29813b02ae16d463d8ea91d4e00c41fd806929360f1c75c8849109e10dc91191a51a36575c3738beb1d5d3cf6b298157204e3a34b0f93c29e4316d414f8f0580925c941fd955707ca0f649934f03a6420f82770c87d2ee931162da950f2aae31141fd4edfa9d623fa768d79d11e13b2e0208f089d8f14946654eb983e607a47464e299c523fbc0f58ffa9c5307c40f48f069b0f361c73f81f71ff5361e0f997309993332424d842f2c8935e677b82031df1335634d86c899975e8c9664c6f8c8256f2627c4f107c12f7e0f98fef04063fea56bc2250bdd2a4e1f280492a1e555c1ed856526552a46282847924ee526a029c3e522b622b402990ca81b7036c42447c78b6a2bd41fd8d3b0f8d2a3601581f3225925c6021966f056202940e6804490db16d49ad83fa8f8f124443683c6887310ec21c43018dae4532020c0410b6a4f4c180476180563bf2180c301048e030c1e48649047e4dcc86e85b51c5234942f3874509660e141e3801701210c06180910d0ec231ba180c0412ca6001478580051dfa16d43b0897118de4f4c00283c921ba12344218f19151a0c040d987c71f120bc40e783e915ad1f1e3b08c6f10860f2400289710ec231bc3e38cd919aa4d523e3c3c9000a25c43b08c6f1e322a340148eeb2c862f7c3e34a8d989e31349aa49718ec233444b84a838a1e47a24b8c005079216d463f8c7d21ba4f4c245848d1d664c9422994391a4a11245f69521256e3ae2485c0ff1db121ee77e8f39036a1fc2414c5531a491d864148ccb008201cc00285b5008643749e9848f091a21ec017913912e235e478c890b06020a4c1d6920b235a14ec25984b5151a2a4c5418a910ec24aa243dc0051dd620a4002804121ba123c2da93d31b0e3b1c86e848d091e122c00284490a1e458466c8cd5264a349443d8f8e9d8f4374246848b0b6a4f4c0028d631aca4c94692887b2105361e7d1900f27e23d824b8cd250c8a25c26bcd0dd091a122c2da871d043e1ebca6d85eb293a361c6bc4de9844a536a665c0051e1600146dd928b199537860598458999700141e485ff1df932c665a8cb10d0932260c390d885eb332c4044041800a0104798428da8de4ebc76740419bd232243f585c1008200146f08f1902160a3406183c91336079c03c87bb22fe3bf417a8dba9c53192411f85b515ea4f4469d80690ff2412416082af270137a60ab8c888e4716d48c685e90bda19143914de1851a030c1e48c890432266a660c5192b9532261468829800a3c2a146c5c1008237a41e480050b8201046f08c8903da437423b8073048e16d441485e90bce0894389828d20fa3f44806887b8c7e21ea414d74b008600c486e855f1d8e4394660428d8a7a5f441468fd90c7e1464414428d8086041ca7487bf0fca38a401581b526fe154c14694389c53405428d863f1c5132262da8c8921b93b1e2da90dd2e962bd4b1886df26ae4c9c24d481b90364162714c10729d21efc3de91a524660e4412e936b029937866f085c1008200146f486450c3e38a402190151d834c148de4ebd820e5e9a714c61f1dfa3bac43dc02b072206d443d4de18b82010432282470b6a00141fd920b2a4211dc29e8de11c523f4483e83910a4e1afc5b18bb91cfb087c1d64e29a822482c21b971728b937a60f680050ee236ea400d74d1a4220026f0c2472c69361e305808c9af30acc35a8d75282a5fd40f68b4a9a93182c279876e9a5b026c36c4cc98936153c660c433004506fe0df8c9fa2de482a628c5c9036a366a55ad7bd07f51b563bb86d494c335e4a29496d892e01a4a29886d90e6179a3d2d6310bcd01a699383fa808301040348157047e023404780170072048c7268a310106020410b811b025e1e947788f0326c63d023d2ce291bd209a471740698082298472680692222440c07b87a5294e043c1a4896d151646242808ef11dbe21b47a0496d839e25b254bc1b71fed25b67788f491e222a5c1c889188f4b440c3d291108fe318fca1e47a59e7603dc4b68a8b1de23c7c6e08f111e820e243f887a52a2125b6a75872512d92a5e6e081b91e2125b67788f1f2f3a25b43778f4880d3433c1f3955500d2060492e4a61800a3cd2504ca970b365a0a348d7831e0d0a4e78c979d24a63ec2145c51b017e28220ecc1930a9a2c5a020c6910b6a0a2c1e4829321ba0764323910d0082327c0e78a61217243748868041193e4444bae85b50c8e2bd4b1883b910fa592c08d80c5264e5f3406197ff123a247c23088c88083191c2da822321ae1fe402041d9800a2ad40ec8c50997715942f282a51965314665d90dd193e073c00285b512b23304530cc5128a5296e52f8a5b0b2a2982491c927124616544944cc18792440c2da80051e3215942f29631054a21f4659ccb3125525664ac8e03036a37d2391c6d70e4532ee86e8c9f0792440c2f0936899672454189891683b308840ec4ab58446433c1e485ff039e0014659895907d22ad2659c0051b75))) (q (ReplayFast.packedGroup 6 0x10ac1a2849b0dae32ca2a0cf6d05e2073c0db891683b743744329299208a3c747bc8f07036614141ff81cf292619044b88849109e00349bc91a503b6245a29cc0410502006c94c8e290b6a004429c81b30a820e242ab90650a26153a2abc0110aa30e2428f854f8c8247722a0c0411e2d14e609d8d29204e3c1c81480690a0f04249f0945289df16d432287ff24cd13860848db085e721b417943d187a22b8a140c28d00ee006c86e8281009e073cae0813b0b6a00d427095f71a761244a2987c70886031432286ab0d3a0eb4176850707c2014427793c5034e1872283d5f72b8215f4304952489c3006c01a804f0502437466484e12ffa3312270c01b21ba0a04027803519921b5c36f86690b6a4fbc2f3854f18a60ac4a0f80b3288a0ee429a945085e717a48ae95c685030a3403b82f3039e191400d90dd092e125488185e128a6468429984430d560a02179c01b02760b562da8af512da4372140c951124205944c74077a42e006e03b801b1df901de00d804100ee3c920eec93112660c1c49a40778036391c0ee82810e3a3014ae090dd00ee05160f381451b1101de0158077051a006c0ee802b050230144ac871d0b6a1efc8d287e51e160b5402d855c85ab4374245848d2b82301499282f30c3e0b52140c01b1e32082401581dd297e006c78c96531bd23c2c485807b0f7e469443d41dd83ba0a021e8cb130ea62c52140c01b1c8d0966183830d122a072449541dd851a52fc0e7801b12b207cc12c8e1f0502374408081dd1c06013c1e8802b00f61efc3f28577101e38920eec01b1e3200ac1468dd1020201ec3df91a51c0616d43f88e250c8a0772140c28d003652fc4ac81cf03e609647018c4d27be08c4283828d0036138470f425984b20a02283c5510aad0a0600d8f3084b3150414694bf039e006c4ac82811e1609641e8c61f248a46f212ccf0b005601dc3df91a5009e09641e885c90a7214242838fd8901f18fc76045c9805601dc3dd917f0b6a1c4c2f3855321620f2e00583ca84b34374ae085b527be08c487882590c7e0e1c2e48d731f1e5f4469d85e70bd20d540808a5a8b931c4c39c8b230f350f4601580770f7e1f942bb90830c7e0f422bbc5b50e261576baa85e6850300ac03b804f0502157430f8ec08abb006c78c810b0f7a43a486e84770b6a08949ea85e9257e1b9c2a984a708d6353a140c01b1e3200ac03b87bd21d23dbc14086451e2a1bbc660428180363dbc6508f19005601dc3de90e90b6a157481882811e2a07763ff81dc8abb57042da8d3b267d150614694bf27be08c496990dd0056073c00d895900ee13843df8541234a155c2ae861f0c8a46f478a85070a7115062a08cee8abb4b4c8188d630aae191484195d71fa5155e2da95c100d243742f387190e26493cbe88579162d138686e801b1e32042c27045518c3e46f2270c4e110e9150643a810709c3038447443d1a60a43c20eec2f1044a447c558406189e20fea00dc04100363bec00d8e3f00360a346d9801b00c252fc09d95c121ba342c270861f0c8a07740f383d11af1077601391df26f61ee41ff884903b9138686e848b091a570409d932505e716d4179442783724c5a0eed1ef2041006e1468041003607746d08061084e380496686410f72212468591691c2d109e146801b008207746d08061180a361c0158d0b2b6222cc65495c8859f0e2c28891dc83bb006c622806100360a34a5f8d0b1b7e0ffc61e8db48037006c02081dd1c89006e167806121ba122c246813b2b8216d40f393251b12492c2598579078e006c2a842cf851a01840ee82cf2b8204eca5f90dd091a122c2e493251a4a31bc7208e5119be0d9642791a505ab491412d42cf83ba32dc03041dd859e018402082d507fe0d9486e813b03ba30f40f38bdf1a520f4638e8d8886cb0ffc0148c051b0e150216ac2cf00c201046858f28859f0184a5f82cf07fe0b520eec1b700524dec0ee882918dd0b560f990dd09161234ae080290b6a4dec30f82d505e7179c38e883e85ab04ec99242cf83e60184a5f8d0b072a477c0ee87b90aa6212469283d11e890776931927080c30a340308db300c238fc03080411df652fc03093df04623bdc0f68cc680c30a344cd88131a3601840ee81f31c4e0ffc93441dd83ba3814922976483bb1924765406190262a34030416787fe138420840619026346c4cd80410be252fc03081b71026346c015899b0b6a4f7c1189765154234cc8ef927102aa32f43df87b70f76002401d803d21621f9486f917f0aba155c1fd816703ba4e848698477059e3dc42358465084e0bca030c1b71aee35ec81b92cd03fe1904bb28ccb00c24a143df8907001600ec01e87a305aa0d94858880f0aae21e423785770b453b2e11f90dd111613cc9b94ec7a9924eba75cc7bd246649e268dc8131336145c9ef8231197b07cc01580770f7e437c8a083ef11651fa6080847f0fd1204e4098e488a7314e449048138a2e266c62281b7297e4f7c1188e410c82524c42791a5102531161468d949337266c0208f2693373c14146899b0b86332c765499b988a06dc09d899b03ce32f49384c45808236e24b8d1db21c10bd602181570fa625c4638428da7e601047928c4500823bec0ab828d19a20bd2638cc71011531162da83fb21923112146d3f302ae0a7c68d80411c8a00ac75c8ec71a16) (q (ReplayFast.packedGroup 6 0x1c6606387308e0f095478a41db976e2d841288b0e833f076c008819f043e5e6c2da82cf0bd217b402d87190e0e323cae086848ebb1244b124723913244040c741db8e4600440cf821f2f3616d486e95c1092e126464e924f293a076a391c011033e087c2da82cf0bda1c1c39190dc8eb35d3422a4755a356144cb0e45c9934a26a43a689a6833f0044886819e8aef0c2c78c44ef8f3e483c3cb43238d921e5a18ec96912b60c344d3419f802215a40cf430f94a629bc12b8a668603022cb3784ee833f1f1c0cf41c7805e071c16e8066833f0044187819f0dae327a16bc31d05ae1dac3ae89ac85af26943ac89a8833f16d40cf811f05ae03941fd42d7833e047c00d830f060244046909109002216d42f685b502fa434c16c87450b923c8a0cfc01b061e0c0488091090022170419185c910fa067c69f8ed105ad0c8e7918c83064623c4481817d063e23b20cfd1011a424424008819f01e24f94ac7874502fa172416c8f2286473c8c64188f112060c8c475419f802216d42f68d21221205f486e82d901d24b44791819f231e1722180c01b061e00443aa83ad1d3a048447888e911f65e743ed830112060c7c476869f0aed0c062f18301031d1f6e78381b91bbd1d5674e81210ea91f1e91380108e47126c215920a86131e14184430f8022489c39141dd861e0772391c6ff0c8a1c8a3aac8ff11f6165c47446ff8b6a2f92291c6ff0a451c8e36b85b507f60044bcd8af5037e1c2c59990e724150cae947801086334f14011424d8e460cac5c283191721092e1268a8f14be092c53b424d8eaa093c1268a568eab295412b8a748e472a6c542831314f91bfe5448a7915020c3453d45c9935e26acb7c896a8afb24acb3b89288aef166448042d791de240448182d711e115763ed8d411621155e1c287448aa33c540f58f228a473c6479185230a81141e16c85068a9f04b41cb4541982e378c6098753177114e635d95a88a0f0d9479144ef80b64f7c3e986092af90d9640e89ae86371bfc9188796861f0c6c187943a8637253418d8956868b0d145c98ba2868b0d1418f831317350d165c3830d17190c764b4896b0eaa25ba184c9233002166c2cb899e85b3253c4aa830d063e253216ac38507021862167c56900210a3618a8a7314c62992140c0a7222e303c3ac8bb68437296c10d859b1545086e5558597154901de03b8b3b17062e3c1878b9e80ef0e1c1848b3a80371fac008c01100823c9400d807721ba12342da95630436088c08a871d2dba0a041818281055a0dcc89d836085030d7c1ae82d92275086e00d803500223c641468077043625640e790dd091612342da95632b82343499288651a4a514c14983ad18361104152912a8437091c061821a80ef0a0403b416f998a1f0ca294077859e01dc027801b2e3a00441468959039e05bc29c811b1f7e0b520b7c01b006a013c86e8011199214d436f86d709de05ba16ac293075a295a167c01b21ba125c24c849500220a3403b8959039e013cae0971d05aa5dec322972d02df0a4c1d691a115c5004600d801110860a34020801b002205bc94c813b059e0c741a29355053e5ebc69e43458022594c0b7813b00360a340208cd326a90c7600d8011051a05bc09d80411a524d52167c01b00220a340b78d0b027601046a9935482df006c008884302de0a346d9816f003643742da80112ac65704027828d0276086c0e7848b091a342c77b81b90c8200d499283c71a4a14ec22084b32a420eb420685e7282e13c487f888b0ece08c47918f6b2bba3eb20b7c01b0022210c00d8011051a05bc09d821b039e342c2da95630276086c6da8641036a43744328db703fa249c322831d068a0b3c6f6431d9baa38cc178838b075a2b520b7c01b0022210c00d90dd0b6a0044ab188652b82013c146813b0436073c245848d1a1600d499283c71a4a14ec60d8441096654841d6807f081a0a942f381e70af2505c30f84f121fe222c11881b714ba1d9c7918f1522560c740b7825a8437437468585b50c92086c5bf8af529b6492c2bc979080230a0400841db8e3217b2008c0110082076c77d42f38dca48b20edc011003604ec17981db25a6437414688650a7231bc1d683651bfe37dc6f88dc91bde1bbc1c582f103d62e7c59e85e317390d9609d82f30a72006c86e92d310ca570414681db039e12440c3801106ca00d4992872286cb0eb41b2850703723ff47b18fa505e20e2456a45398036191401a87c68a0f079c1b281b90a0e3e7c5ba8fac8a0f147cbce854e86cb0eb47838f9d1eb65e748d442f385e60a340088db285e7006c881801b00220a340f3821b05e63ff47f997c5202e19047d283458712144c8ee42f38022006c1a2821b1dee06e417943458a0a147c7d342f38c82079c1b294928503096400d40118036004412cc2232205076e2da83fb030e192410d8af505e5004600d90dd03b64b4c432804105024a6414680111c16373c17883451c01004612c801b21ba076c969886500820a0494c8e29051a15040d980110aa23c9a12cc01b006a076c09d8281051a010469e83e92bb5076e00d929921ba0a0414680410b6a076c70a8e171c02312c705825910ca373c1788345839e06d448b4259827601a4283801083b7006c140828d008214e486e81db10ca4a642a081b310ca073c8889103122e32ec12c94531232) (ReplayFast.packedGroup 6 0x45499e89931e321344267890d1352429c1c287af28920c72054c03528a64444881898103ce0f1408a8f1904da25a41c48533089202a44c4426d84da471c85289718086019a1e2c535078a264a3d0c7a10c6e031447089471dd5255eae0804f011a3434011840d209e25461fd976107c11e869f987a0878b143c2818fd080d700c41f283c5115a250403580538302014a3d0c6371b96241c4a886372a1a1e8479240a988a619b433f80a90ad925464a88e4692ab4f3496549518c6e25444838f25040e010c01883c70aa611244aa8e2312ae2624054c0a908b20ac405986c902f22ddc23689ec92af2d5c5f781792be125563b0895d142925464a8890692a7594441792ca92a314d479885030c6e264a2bbc3570aed253e1c48f94894711e428186f30945253623c8ebc928f02fc6dd4431804210c2483c9071e1d08ce11a82330176415249ac8490f724354922810a926710fc5bd8923a3922df248dd17b200d241e7a08f3312363bbc4918525120e18ec20c884f234a23eca718f1d1dba36fa483c1cf120e149401a863b0832213c8d29641161e3c7429a942b022a079c12f80c51591241e1ca81b51bf10f5eae0804f006a04ec3fa956d288a3d349bb86a707ae15b44838ae89247248c9f9829e924754f4292863b2291246e7a08f331236248c6df82070c7606e48788931aaf649c2491ce732f2e369a48dcf330c76246c1f28976920f6014483491b800a3ca248bc3b10c79242e99c92ec920f14d426b8bd49207081c92f94e891db081c47648fb8c7623be29a84d7132523b6114894091d3540488c819290fb47b4867934b294a011409a47278e4e4474710487b8ab606d431b802b2bc121e612380c3042a388c2b48bcd258121b6a3e95a290cf555c036950e90873eac80d81071d1120fe2b285e6905315a4abf481dad360f82352c6a520023a82409c62f101f0e443f8c23703da4e4c91747eb83ee5b4a3edc11101091f36b21886721791d06be487410dbe0fea3e3c53b2e411e7ea6f8e7e8edb3d5c5cb8b2902ca307a3b5cae7226e2ca23afcc6f0f3d1d5e897876a8b0f12e490542818b6e161a053c0a705021d5c3b6875f18511d5e14080a7178e1d5c5e147af92b6269c18989528f4b08549eb479f8c5218fc81a4765886e482a179c2f307f51d8ea90920a8e0f1d94383473f84861cfa391c1f31af1069601881a48e0b18b4b0c46458c8a600a367c48b0f991b162028d908d4b0c14bea426d84da5fda0ecc1ef03b106fe0f481be8d3f4264ad5468d9c1a56ea218c019086119267ab87228c8b4fdc668463d8d764aaa305c1f51a051766683801080c70adc031457589224bd200dc49100350bde2b082f68a471814325860b2b3e023a26ec0372f69113e15e97ca86eb17049cc432b8b8244d2167c20321dd07663138c58837f18b4633419f87f217620bfc0112eed043600892a4821716bc95a406d877201b2031c2c12b8901060fa96548037025c2274011802201040cf8abb00360434322810b065616d4385871124164a3c9f480632cda05fa085c1bf0022043432282cf0082067c55d801b0e261c44085920b251e00bc58b81d92f1e5624157948c837f0b3c020819f1576006c08687130c8a00442da8773021600bc30a854d0d3e064a085c19f021a191416783e90215047e78e8cf71e31043608f8041033e2aec00d8011030e342c0df85e30219093615982c303a5047e020819f1576006c008920b023e12cc86e411f8022047c0cf928f2416543426e411f859e01040cf8abb003600442da811f0bc6063ca72854d049a1c1438e97e91a3d0936020819f00222aec00d811f0bc6482c167818f0d4a15d20b8c42b07f5047e020819f1576006c008920b21ba1b5c25981be8037067c00880410b6a006c08f85230c8a05a439c8375046258c49f786152a4e349464d81710bde15342c181e70cf248b4a2b94490326048401783e9049a1b12291c11f002216d4a1282cf1cfa17b20b8c649042a17ba08fc01b033e16d408f86450e721e9208fc01b002216d419582cf2a4e05c40218d0b2bd614f408f910125a617b40c390dd0606087c0be8d49023a34fc291411f80220b3c90595210656006c0cf85b50bda087c969920b005e549c68583fb0922159c08f868d25c9047e9cd8d3f023e29722b3c68d0c7905c62da81708a670a7c7e24379ad164c520b8c2cf0bcd006e00d82cf0dfd042e4b9891b0b2e25da00dc01b00220cac017819f008216d43cf804321ba123408585e7241646b4256808d2096347c6a686cf1ac10116021808b2cde00bc15882c5014a02bc0b88044821715842b385e126cd006e008910d00221e7c10f82cf0036067c02085b52416179ca9085332342042c54c83790ec51e7e1678b1a8ea72d9c5a1875316c9116e22d8f0703da3a6a3a6c943128a1d344a3445b83d607dc746410b9d5e586c08544318862116a085d06320d63abc8378f2318de042a195c19f07d20caa085c10b07fe01c2362cf191d363c1c6638e0a86f30de4302445b8166116a0cfc011244e067a294c5291ce6143473c4301809e0c020cfc011059e1e7c110819f23ca34942da87af2ca61f1c15582b700b604ec63e86c503a6179c78c890b21ba12dc10d47c78022067cae08e230022067cbcd93588f3f00440cf85b52b825e6c2f485ed00b6492a3b5cb5513d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c442488470f7222a444e8e3a950b0b0405883e10b025a6c55a4139893a3a74090840b10ea04bc26b813885e748b437182f2950300845748c4f25fd29f615882af253929de02793df10ea08ec095929c94eb14f432c8992935b02fc53140d18816034453a910303ce26b253ac40b01a2035414f49ad8b86554c36840d1935a0344200849d081629dc14f85c31c8a28c490b8a8114e929deb118e4494eb402478f83f11f01034620080d094bf18ac0f99798935b145c52f484da58601a200ac015135a29d453e8a7f14ee147c05f8a85006a020443a80f70246052c919884d1fe92a16542938f1fe92a169d08e8894ff39dc51893951f5529f653a8ef314f34ec43dc88491fe929d653a8ef327621ee4424959327f926b633a8015a97e00523d8c89d2296477a00aca79093a0a7c2e18a7d150a2fd40028a7f047e396405f80151cfe18d47fa89ad1092212c74d922322fe08445a2805f1d5e06bca3d401588fe08fc01483eb0246005404843eb817e052c069c7d50fae1f148bf936d01ad005601480bf00724ea417f83eb07de1eb43d881f502aa0054915923301a52a1614f85c3093a102c3e78a81a5fa14d4062976694ff03f476b4a7d853e170c53e4a79a97e102c008829f0b86001453c906d14fa3aac8818a3111364bf40f38217201200e47c08f1f005248243d582fe94fb08fc01393b1020e29ee3dd87bd22fe48cc05f82ff25ee052a53cc40b002200141ff8a791462226c804803900524ea253cc3ff000a102c00893b31d5529de5188e4e94eb393c90b8f4694e70ffc282955c87b71bcc1ed44a98dd612a2537c6d728d2448ca2949ad820607e44d6486990d247e2532c40b00223bc2406c51f0c6a3fd4424922322fa348a1f8c47f0b6242f40f890df07e22032531d3cf271e4e82434c2f110d1297eacc938b2b412976104979887b718d41ed4a5b8c6a0ffcbcc4a578dca0fea136c0432c5a09b40334a55a6662022529c1b50ab6577a4abc00512ae40aa0bfc2310ade05fa512d34f0f6e53d247dc50508f223ea4d7d163004526b6379851707b526ae017960b00cd269e21484c092ab06d44aa4989804619fc0af4981800a3c9a483c56f2bb1198633080110cbd1e7e0da8cce8b9f212486a879e87b7173c8e883f524ea103a18cc3db29720c6240ad14f078d202e00290688ceb0014796459d91c226242338461134a44644c0457f880e4b2c41a88930e090b36a5782cd0afd11d62b984491801105ea0194f287af0f5c0298f1087af241c02986751e1612ac02793f31dca142c0628635082e0f5c427884b0f4645fc4298db5017e017c4058a4307aa28bc23a9453144a154c2ce4475886e0ee423a8599147d128e8be92230de63774251467580a6205433a8e69134e367405f86351d3d269e00293f31d1919d6483881500a619d4029881527e612aa4cfc1fb116526760fd9700933700147464957a2f63fba40ac0531e1519d61ff850b0c6a07ec20a88490f72477c6da43df8d720f7a255c0051e11053e31091b680db18dc12f406b88062052029c05300d601b409ec0051e55014e09e8053029d05d6ab185bb091e538c711925516f61b3a0a7c06b00da3704bcb8ef0827b4fcc036806b027a39d4bcb8da8827b01b4035813d120e19046b3814f0a16264c29d803702ea094602793ff2ce6565c8394175809e59bc43a95c1006e388c3e98bed078e158c206895724aa00840bc8175086a25044939579204609441d0896888f70d34076414f839e2fcc493413d827a12ac036413d80da142c483406b80da241c23d814f00d60a7c31d813d082d199e333867488f7053c029806a829f01b4483806b029e11ea47dd79f28a511ee31d83ff0a165024424917d197d053e035814f155e11ea461c50b290511ee0a7806d120e18ec0e784d70a6a230c58797c50b5e50020bed6632dd657ca0a7c06b08f6241c03683ff0a1605f40f783ff2812213c8d2885124b221248be803529c63434ae0863b302a23ec4cd8389256258e4118888b0246053c05f8dc293375e5c6db417da812213c449884922fa00d4a718d0d2b8218ecb32981511f6520cb1d855328a612ec0428ee702fa16340dc95d91bd505f68ee8325063e297c0be8a7e91f7388c5f694530aa6158c2e5840d2c7911ee47d806c80d701b4035847b0f9f0014722447ba7e611ea035c06d0c76241c1ff80050f9e01ac14f8513131f493477d406b840e01b423d863b00920f94035915a8f9f01b423d8907131e0a7c31d84171092081c1ff85130f9e001caa1800502763c9c4cd863b082e21243dc90d5000a2dbc796499ba1aa1ee4018810b27b208c4b56498f840e01b423d863b00920f9496c806ba13e01aa4bbc1b50ab65e4a23dc06d08f6365471e863b1d4511ee036863b120e11ec29d965688f701b431d88ef040e2504483847b0a16264c10383ff0a16502442487b900f203dc3e287cf000604ec6d896811b5e25dc9c98dc292ef123c1158715098e30dc5f649738ab6547c870447b87fe11ea4a3d31d26dd24360e78910915b07b44a6406d80da3cd23d7cad115b20c1c57347a1933a26942c589a089a3514c1e2c66d2f2901b631b8eeb00da03144a388e0815315cc58f406d8c6e1e840548053aa1e555c88188ad00a601b2136d145209902a63d08035120e02a4a86911122060f144c484bf0976) (q (ReplayFast.packedGroup 6 0x184e423836d004e22ccb7186131e8d211e20096788a53030cae08e4d0a5214e67118bcd10f208542b485392b3614fc1504529ab82144c294898d1c9d14a628085290e22194c423886c931b18ac20c884b22fe38fc9d0897f817e38f2434c7110ca6211c26392872dda122ca324847888210fc9cf92b30abe48a2411c0bf0d6514e601b81c31f05144e29c84eb0a251d569058027116610440f388490f72227407b9261280a4e32289cf470a26009cae084010c26394c2928755025e18acb9795868eab100429288b303ee18ac78f958705f25cba309c401004e16de29297091165144e01395c11fd21004289862b279e394c9bd884903ee1ee478f889d2ff204bc17c45399c9a13ae24483fb2b824e7c2db84892b82013c9ef88752ec20f8422684eb25661c5c26045139f525bec53143d58c5653349d041bd8a22030c29c8027037a58bc1ea8f4307fe144c4cf43d59fca07ec52d41bd8b82013c24483fb0c2600dc43a8131025e0c640de83e115d2152c4118022837b04bc711803709125704027844d09d60f549e28755037a5a2c1dc93091b1a560408b46138c2607ec42391df0f722124aff4847a2f63eaa408c489089a13ac99b84c1101b1c2408b45398a72393a3aacb390dae1302359d4cb2741184e01385c10816100406a862515964dea29cc40b01aa38f2288d5c10186144472485392b6a3cec26b8613082200dc10a856910921ee444e97f31d3a21d4ac0812d0256115cb8389848c2756d401384d71166104442487b9113a07ccb648fa48a73570402786131ca63cec01b844b0a71184e72486131fbe406c05f81f3247e4e82309ceff0802297a29cc215241615a4a72873715d232e2288c5110a72009c7ef85252cf61ee442485ed8c6a106229cd62f0a23102c75f80d51ce10f7e35d83de85331c440a085ef0bd6571c14c84c709a303dc408429985324e7a14dc71d0432329429d829b1b1d050628087110ca605049148bdd273e4d7a141c40b050629744c644518bda14e496143db898e14e4206436d8a1614947f142a99b12130214dc4c50992362414cc3b907b10a0eb9c8fad0a223e9a04ec37b05e50056027887527be4ffcb37812b01ba5cea006c0151b6a003400a84aa80ff03f423f81f910d1003600a800d081600441ed88470f9201fc091809d1e2218d420c884b10a245fc92c93a11dee534407b814b1dc906c601a80810fa6529c45e80230136458c268409d901a3c1a03fc7c9108e00343aa8187006a0f6c20580112b821274061888b101a3c1c78886350832212c8bf807f00be08740d7809d0922113419784fe813b415c14d407f9116090402780c5030e132c01a81cf117a008c03f83e10c1e182430990d307f613f435784910a7a026c3a5809d145e280c4ed8a4b13961acc141836b06da06ec0d882a880ff222c12095f72b82114422693c5058e1254971810f065e0a6403f93e528360ccc29e86c105d92036772880d1e2122f60af8bbb10dd211e006804f093a4f7c43a8123108e564445e4847881600444bf88471082264422283e10c120f5a4c8ca731f6a3a4c53c903c92ff0344b194951817e3eda446c87527be013c274947912a1003644683db1e261f2420084111092212c8bf897f000e003402c497f880216c49bc8ed2917b0464bf980c50f92231a446c04f2b221d521edc49d08160f6a1fbd339009e57041fb4857806a215c06e80e100460fec57485d307c247aca294857806a565403f8a810bae008c07483fa8eab102c24e87550a6a031446d87c9817e3b922fdc027029d147e690925a89df1d3c78a43f7a7fe59cc15783e1209e069a1edc51f2b490346205861f07ad005600a80d104750c761d9847f0b520fdc3e49651111a20bc2b9888f258e17ec00484450e56215a11dc0051b71034600a804f01a2440c01a8a31242e226c0f3821701025d0c07b851702720f6c71a8401047504e601a808110ea013c44d8a3106390346a5f80d081b71b0427740d1802a03446e18d950a2e10046d7862b0272105400380da8beb11fc6d740d1802a516c6e180d1081617d46e040d1880236540688839893a5b3c6d846e3881617d606a8db089c31154278867b0cfe5afa24fcb2f1b510fc62708db684773c7c6eb83f11bf504e620a88490f7251bc6d740d18c5636fc2828a912b0e10dc015920b1b65005624e801501a204e488180351462485c10b93df10ea0204132826104c62b14537823a863b4bf406e8a77004508ee11d8625063a249c0db8ef884773c7c315831c82730054068823b02710fce3718a56847708ec20580d52c5e38f211dc3f301a2127c28f840b01a20fcc06285f1093a08ea24fc875025e598476788490f725d6471e423b809e4f7c43a959104765fcc08c88f9118e14f427596fb0bea5bba1f9c0d1093e102c06a887502460fcc77745f5a3fa0f8224fc40b01a2127429a84d7009e17c443a80c511b65bec24f8a8518e1127e24e840b09ae14d4027887502564f7c11d966f0be25984424849f07c247f49f396ef0cd65e3c361943712fd127e24e84d7081614d445e84010be21154278866d0cf619fc21483fb0e924f9c4bf85a71332264441c846d0bea127c4ca88ef132e1e0c3614a89a7ce5d8455a43f38c4a526c4278847112621041f9844514e521362b2884c8273100409c887527fa048c24e8e9d0802) (ReplayFast.packedGroup 6 0x21d463880b11e0602ba0a2c12302cd03be23c883a81a307cc7d3400d81de00346da40b9818a236a006c0ef0816030c0a28035033e003406880051a5202e4205852881a3102c0088f11072a538c783840b00220f5406887c91dca16bc0fc852508322124425917d22fe214c02f832b0b950f56a718f071c465704027840b0022030c9e9818729aa11343e480c507c219943018f150c6a1c843768a48872b5704205801101860e544a88ff71f6e4e84292917f1096106430f8c6f07ae1994296848919d50e562058011006a0f5406883ef2856079c3e484d10a4a1064425917f10a6017c1ca832b08e113469ca8f9c87df102c00883d501a23b943e48035081600442928419109621448bf925900be0e54113808529c24e8407b927d1eb50f5620580112b82030c24493d329a616eca29931b24d6131c29680c50f92045478a86610c6a29243768f068657154c2cc8a60833f0514077800d033e443420585b3033e4434354840b0cba1f2406294e31dca0a0c2968a3485070eb4bce8a0c833f12ac0cf87c91e263bdc141850b1e1d067e19580352b82102c061848927a60f54bb9819f273e3c1c1f687c9018a14b4bbe865f18de0eb408896470a210f564a890411fee0f547db432b881617042d985c10d520cac7dc8ff90a4a208a195c40b0b821aa432e81cf27a6546c3e480c51096276c42995e328a628fc21b81b70b32604c7ce414581de00340a283ef1c460cac2058011018600147468d29205652b431a8563081a07ec268970087df03bc00681450656102c008895713360cae20580111e2257040618e410656388c28981fb081600440688e23004e030c8ef937b0f7e0fbc8cb85cb0aa613441fc848d081a15e468f432b88160cac00882290f9203144654513ab82013c9e993df29aa183c65c414581de0514289840b000a3a34816962f0bfe40aa289c0c301de00340a286250a2614e42db4625ab82013c711803724162f349cf92b307f65a2c055d7ef05620af4055890a8a7357040278e23018612249ef83fb2ec20f8422692c31e21144e077840b0b8219741eb80ef0a2658bc7894513809e003407793df09120fecbb083e1089a38f49ff888d017e149406488da828b003407784ab0a263c4c78895c101861004720862b2f32104c42487b9113a03dc0a2871d0e4505160a29771098d144e00285390a263a3229cc5390c2717042dbc40b0b6719741eb453989124f7c1fd9761039e1704205865d0d520cac11495e3157e2dc42c68b6a8a530044557400d81de00347864513a05a585c7f7423b8b6636e20a0c485232103be0778141047510460028e1885370a6ca194141a97e104400680ef1b7a28c40a095688a2327f45068307140505066d88035258a370c6d98db70a4a156c0a044718b5e51fa208d4bf018600340778dbd082236546e195c10a7210049b88db2882337043718dc285f3142c71340ef81de0be4208840b002204f45188005084b4e5477d4411a97e0be21f5c8652c8e0fea17cc0ef001a0be490b813d2206085c5188981000a3bec01a933d07d50fb6152844108490fae0028f2d1e2e3b5cb5a90bc85f303bc43a93df00e6440c51892172222079c10b826328b2099413082a9018a0be4b7d8f1f11a623244688b6d061a0c1c1c688e5119e50c415243dba72a3b8a17cc2f9017e18d447042f994fe1894a48970312b625a442497c3061a5a72154c13917e90a660148efe8283082c36840ef82820be400680c3055208fc00280ef246e0a7c2058011000a009c14c944081df0a7c01383db025e1254048801d007203bc17f80f725f10f6e00283db07da5c6409183eb053d0fb6244840b0122475400b94d3195d0f6e14f8005004e3dfc2928a7b11390aa620580c3001a050417c823f0022222c15483ed2d22102c008823f11160fb41b695c1009e009c459841110921ee444e80f71eaa11c40828f1f2e1a123c1fd83db0b6d11c607b95c1009e00447ee848f07f65c2c56583db8b76388c5bd83db2d1e130a1f6c123081600440978a652e5e0fae05f85252f490aa60a0823f1116570402780c3001a0be41548471133a18d48bd83eb091e13421f5c3ff07da048c5a883eb1c461344278941708190fae01383eb1ec911c6205801109ae18d420c88490f721ec2154c23f111657042058011025e0aa4244863508e2134601381fb2cf647d43dc86e71092484c93544718c6a5c0420988490f725fe444e43eb81f20faa154c6351dda149420c88490f720aa444e43eb8a4a0faa17cc141297e1f3a154c23f111604bcbf9429ba17642f20a0c141053e0a6c20585ff000a3cb400289ad1df50a6e14f80051e5a102c06a8f2a853321243dc967b1e550a0e31586b2837b54442248470828300340618511037a144c29482f90506065c14c81410d3d0a0e205804f2b8214e414d8401053214040a082a90c560a0a154c2190e3a0aa214cc40b009e570429c829b004e184ca2582990a7613449db42998ca60a62309d5c10eaa3d341df84e123fa152e44582c12c1d0a6e220843f273e4acc1fd855f091e12b425a84b3053621a422885e7054a21943a0952104e2141a270cf4d1ea20efa17cc027108e5704027836d082222cc424884b03ce1ee48bf889d01ee5bec309970b00be00dc0d7927b2ff2123c17c83fb025613841f08ae90a9606442df83b9250d))) (q (ReplayFast.packedGroup 6 0x94401b8d0d052b4f7c30483d68467003403082470c2506ae0b880d9001a018431d85c108164f7c24483fb0356181c32f8e230276144a0d5c24727be06e42e0865d0a3e249a0b8c00d00c218ec0b882071f3505c606c8e49001a01840f7800d27be08c40dc80610c7605c20bac45509e206aa06cc0d9001a018431d85c1081608cc9b4855302ea538c14a95fd082505d606c8005084a018206cc3cb2b82013cb8e823304a20db40ba8ecf00c2538c00681ef037218ec2088849109e45f48d2825b04be08c4773888b05e258ec091832501b110461e595c1009e5c74119825106da0184a71800d1c461704a1194930a023bbc1edc48929aa49ac22686652c9109461b683db00c108ce1b68eed06da0944030800d03de00d40dc863b0a2e58cc8ee8849109e212c911917d0a3a46948bf817d04b6017c6728ce7046509461b68eed06da09445e58ecf29a203dc23f800d00c218ec28b96331092488c8be90c12dd61292128c36d001a0184128800d00c218ecb1984111dc509469ca82508823212c8bf88490fc206e4100802912e50fde10090ac87970034030863b079610040dc81ef046e585218ccf4d06323d44a6143cb818a102c03085c1001a091c32e863b28e223821b6d79700190946bcb8fa483d35f3c424416b879605aa0b8d6132c6502ae1d884430b7e05c2038d21925c9018603080ab08220014038910d03d101c605580611be6003403080ab036a102c00880711c3507a620580110156018470d95b3001a15c46d040ab800a0184795806108e207a488680aa83d3003403084c481570184238800d00c20014a058e4480fb06d4038406180c202ac6e0406180c204ec2058011001a091c01a804f2b8244449ef966f22060fdc9ee807d28a501c60aa81e90c85018609d80ab1b820184128804f00c2102c0088037241615a400682470c4a4f7c28f978f27ce0f84226856720e64ffa030c06109d6102c008804f001a091c038871d01164f7cb37967526720fdc09a83bb2a9d01c620580112b8201840068247039e13ac288804f044a01c49ef848f07f64e7cbb084e107c2413c31a83bd127a24442c6893e80e3003403084eb0a22013c2058011260a15e41b684d680c30034288807105f215e42058011009e00341238535011659cc477893b07c2175c0304071881600442bc800d27be08c41b6945b00e214460f68d9480e300340388d9b036a5852038c07126f600acb6d44d7801a135c6cd8da7036a142c8ec825a89af56e4038436d8af200342008dab1bfa02848794283848e2aba055c00d01560a0c288836d0d6510668bf8b468507135c35484270276570420c817529c60fac71180ab001a091c20594d52df6031422686650cc2190414197b91405106605584d70d52109cae0800d03721b6c288836d0da2106236dc00d048e073c0dc813b08164f4c24494d30b76514c98d926b0a5a5bec06286610c82276a359c419109645fc0dc86b28d5302ac00696fb0c8206e4a2386a88da3212c8bf86b3adf6017a354d4612c663f7234fd62b065d182601b8e23009e5704304860707c20fec827968b0819197e123883d045206e40e78abe8b6f388c289454bafe65ada29cc247107a08a40dc890c89af02ac00693df0462135c0f68e4c89af19048788e4c884f00349ef80ab009e091c205966f24b6197421341dd8c62584ca7940ab809e570409d800d048e102c008853903ba00d40558abd0ad2482c1108cc52f1e0a841f084290eb21cda055c00d048e102c008803524f6013cae084d701560f84827854b273e10fc1fd845509e215be99c80908a9700d402780232b82514c31a92610a962eea055d5c1006a013c99080230ade514c9cf80ab07f515be01a927b2b8249847a891fd0a9704442a544d78b6e003412381cf0372102c00885350ade135c32f45b7801a091c0e781b90816004424e853509ae16dc32fc0c528e227522dbc40b002200d426b85350372013cae0863128862c3c42788930b6e0f848278023117a29f416082bb03464bb442b81348b6f18c4200890683bb14e40ee8251881600341238011006e0942150cae91e9e16040c98191055e1aac10f82a083bb14e409d800d048e073c0dc840b0022013c2db808b27be59bcb3a93ff26720fdc09a82af0776557c14e83a7044a0bcc0ee89110e46390a31ac3c726a2008a2dbc40b0a6a135c490456f8c620a44a308fa48a7300340dc840b002214e432094611de514e6006853927be06e411891030c6210040f396148a73112c2058011009e5704006813b048e4f7c1188539006e18942b4920b0a3e5e3c9f383e1089a1cdc0f3856f198e393a2b7c037009e570420086312886212442790d5112657642b783e1089a1cdc2b381e72622008a29cc40b001a4f7c1188011027613ac29c85b71d7e5d9480d45b7827614e4205800d27be08c400885792c66213c8d281b904b607b40f48e888af31904006453989d6003420086310a720a442b88e828a730034318966110920a449c98e3e8a53091c0dc81cf124d1446123840b0c3e014a268c0f91b5d1316318800505223bea238c00508160044796407d809e570403e93df10ea4ffcb37935d22c60abc36c43ef833a4bb217cc51705f10f56adc8d94872b112c097976f1bb24c4c047432ba67231c20cfc48f02224cf436d84c480ff16bc03f4167809e) (q (ReplayFast.packedGroup 6 0x144e00290768a230014759450b800a420a282c0051fa513ae0028f3289c3001479b44d7800a3ce2262c005196912ae0029080894b001484444a3800a40c224fc0051fb111c60028ed888b700147c54439800a3e32213c0051ec110960028f88882f00147c34415800a3df2209c0051edd1046002905c881f0014792440b800a400a200c0051d490ffe002905a87ef001481243f1800a35321efc00520c50f6e002900e879700147f843b7800a40521dac0051be90db60028fa2864b00148064319800a3bf2180c0051d010be60029012853f00146894295800a345a142c0051d1d09760028c7e84a353b44d14233800a36ea0f4c6291c25078e3a08c1483575e3c48b417f806a5f74888410b8d7e042a0bec0051e6105be0028f0a827b0014775413b800a391a085c1b70ab60174bd485a480c3570463d40498362046a002c17f000a04f2006c04907ca0f7c01898052ccd001e21c88b6800b00349f9829f03c605bc08580051e4e05f400281ab195a01840f18e23053e05bc103863b000a04ec90d88490f724fec50a8079000e03dc76b848f1e520fec1ff91c901324d020d5c29f0a4a05bc0f18005091206ac8ea85ed025e21244978cd28357078c0b782070c76003414f813b00c248740d5417d83c60a7c0b7810b02fa0a7c292816f0c76078c002823303d20ffc4c7423383c605bc103863b000a003414f813b00c2486c42487b922fa4b3468781aa83d3001448d41e382de1f3c14f863b0a4a00348a4921a83bb04bc96e84f883574f4ca6985a7251a50e20bfd3f3001905be002816f1e1104f62058061002204f20bec00522f6401206cc7e71a4d01860308675000a036208fd2bd054a1104a1c40d9823e01840b780d9221a05fc72240d9801a0364030816f02fa5294ba4952c82fb05f40bfc4010ae23c220bece7f00fa3a3208fc061027a05bc030829f023e3c220b8c31924f505be0ab800c81b3018406c880b00c203640b78005001a055c81391c502e23a9c886807d200905c60068157082e409a0b7c00501b201840068157053e409c833811f8a4a05c206cc00501b2047a085c63b12050366002816f080201840068157053e18ac0be80d9021505f6006817d00c2055c315816f080200c452a910304da444407b840b0a6a440c2e1829f11de25942f088fb1e3a0e24814410b8c56170c14f8e8d02163a6a0bec061001a055c315816f08020a7c0bf845b2a8605f20bfc061001a055c315816f0802170c14f974b0062440c888826d044e03dc207885124b2102c00681570cba010c1eb8a75268e4d740459629102e26aa0bec29f1d1a3a6c8308eaa82df0014030800d02de055c31584010b860a7c20a88490f72200c255416f80c20034018816f02fa5534722417d880200340ab85c302fa4444a53810f1fde40247af94f308fe07a20bec00d02ae170c7468eab02e353cc42788930c62100411b95d903de520c2c681dc82df003401881712a9a00340b0806102ae05ba0b8c0610c56100400681570b86103c42490d529be4fe4815416f8b863a342e794f2823f0184796410baa0653ca06cc45b2a850186433800d81b200146dc816f07fe03646df810b064a04ec08f8073001a091c030863b0b824f7c28993d31c46181c476410b86da003408f806127be08c4a4988490f724354085416f800a03646dc816f0a020c94ae0804f023e01cc09d817106da4f7c43a945b0912534c9e9869f0b76204427b416f80c2003408f89352811047e08f800501b236e20a2c55b1be1047e06c8061001a091c2e0840b02fa047c6178da7046605146d2816f052a366a0b7c3ff00c200342ad88c2828b05f408f82330be203646d38c2d18620184006863b2936212486a917d08f214141ff81ef0b5e4304b1d92a121420a142aa86e900260ed49a2885d046208d445a888b0e5e051208fc061001a18ec192811f02e205bca49884922fa5824711804f2e3a5704499945282e3036428585251bcd05be0069493109245f406c922100c1047e2058535001a036417c9493109245f419280610c76430486885530ab2514c21b817102de36f459783f1023d05bea29804f1796264c0b783fb0c0e180c445946d07c105c6006917d00c218ecb1d81ef21aa16bc0f180d91bee37e46ed8c3f09461ba40b8417d81b201840be8c2f27be08c40bf860b1b3616dc0be80d9001a4f7c118806102fe182c6cd80370b5e07bc31d85c11b4a145ca498849109e45f486a91a5218258ec24f90a103be096c12e85530dce367c6d68153035e0e1c39c81932a020a5c180879682ff03640be82511b5505f6ae0804f00c2003431d85c12e3a0c940be94d328a6154c0bf85012bfa524a0bfd5c1009e5c74a699453091249ac26186a1022a0f6a0bec0d91b6203646de8061064a00341b69493109245f431d90c10aa6514c21b9223109e46943d1817f01b205f46d98db72bda03645e58dae82ff0184006863b048e102c100855b036a06ac2cf825b0b4e05fa1b6c0d90a2e14946f2432581b2370c128c00d00c2510c4278893109245f4200863b03de430411b95d90b1a58520d5c00d07ee01820b8c47921aa45f41ff8061001a18ec0f790c1269a154c00983b7076a23ec9a293ed104203f411a86ac81b3003403081b901b2081c4988cc681b305c406c87ce82e305c40068061048e170420581ab084e) (ReplayFast.packedGroup 6 0x14c00a80c5027a221c2d2825904062f2c270862706320a44119420389c2014c2d281ef002a014c09e85a50c4e2994062888704b20a8410e8202854319744f642598a9628346a2820503de232a101c20300fa0ed2101c203017e146c18885a90542109c205847f04b208dc1d9803f080a1eb494f90928623180c22d83110bd9080e05f851b04060a8421382590f5a2d1a150c62705210966911917d2bda5bac86142038c0606cc150405382de0054029843d002a014c062813d110e1f5c12c86d10a9608dc0978dd9040623323ebc13d110e0314506443daea604ea102c33d1bb20462029c4e1040a2a4c018813d1876041c3d8920b086e10f40298410887b218c2074205827a041c03980c5110e29fc506976d0231080ea4095f880a707b49868802802b05bc00a82030db604f428d83890276081401691e32206046c32e826d2666014c29a8bb6840b1b6c44385a50712042428d8205087a3d6200ac01502dd0a863ec805f02461eb444590d516d1005610182a1008604ec01691e3101244348d880150f63138418c81bf081d0056ae08014854304f415088870bfe146c36d8109071205443eb917f046629ec02f42a1809e04f436d8109110e22ec06283890a3605443eb8853006a1ec42b4920b086e5e3c15092568f6321240e788c8840705bc36d807302421ec41018a7f09c2103c01882cd0ae623f253fc0c5118e29f6443813c84071b6c3d8820300f21ef4919813d0a3659aca50431188fe0ecc202831094f706cc18c416b836600a48bf87e302d529e6601840e94ef16bc9a948bb8db604841c488f11176231a036c20500d929d62da8af500d129ce62a8c57109a38ba072c0e505b1299607e847094c746fc7914a6198a25faa100c3890de6080252fc1211d3a0eb45474a5d843a1b6a52dc71d0966482c11249298c8e16d43fcd6310ff21d1248fd5211eae514a28bc6ed0de6145a48ecf8128de419a237c921125211a4231846f123a247cab588c894af16bc0fd91ba94ab16bc0fd86eb0c6646ea0fac55b036e07d48624997a4da558a4cac997115e2652529c42b22612946a588be6949f3ecca8c8fc69497192c73c41b5836a461a524c5530c6e430251bc6eb1cf128d63028a0309ee592421492fa93631e6c08e483f8b6a13a41fd479b8c8e16d448583550bcd1e5632a95ae899310ac3bc41438022349438885312d320ee42644137826e26c40a18a4e85cb16d432385e70f361e541728cd4894312841fd477990e620fc22143999ea614ac8e387790f1213dc1cc83e322d9051e0a380fd020e398a0a3cf931d7d050e05b814702852886293851b1c59285e08e8d3f11e1263647c841b11fd1d6e20f898d084110f691186f3087a1d6a100c637040127260da840a86670cccbef414393922ab40a18a5092ef25dc6d94a1583722322506c53511b6144e287851b0a25280e295848924ca5362367c48f07f616ec47786cf239127f639184ab05f21b6c02084389397169418c8471008213aa4d6c449079d268e2ad81f52d95267e8d685270d7e28da4ced1b32675042e319810a910b22148748b4493371b5c3934993881e16bcaf384ea93231c7c613498fabc6514a4c6c64b0a6d216e8aa807890b35e3c9944473a8e2370a1e7c3cf1066216423947f38fe6216a1f3d0cf2aaa0f9c2f0842093035e3c0554973889239124adc62113412566acc906692af149c28d851692a342cca8443d987c60f641df939f095a0fea0d5c3e315de06ac1e1493f9eae54841df493da57a0a943559452926b2384499c8d50836236a498c573152924be518813a83c71cb428686bf03c5014e30f805284db0d24136452980aa14a2100c20114a51c9e01b872680d70ecc035400dae96003248dd6fb1b81245e20193608fd703fc3f54053848e014a382c4050e09018e15780629223125c661490d97120042485d0d70021241ebe3801092075d7400848fba1720042323c64700210de68d883788a0f1e6428348ef88822dea476c4031c21230e01b98048acf10b42b340458572011218ec62106391c7e36b871e917b54847ab8b36916f14642a041958322487c0ca48b58ae642fa446c5a9111922ce2b992c917c2119c50b489d9b4e3aa43ba8ec2911b1bac68e420f841e01ea443c0bf04650b4620282d090db19445d4486983d236b2433c2c10b022882028c051058d2196a0f80ca90bb1d3c03b8f228e3714c438d48578e82292a085c029021521463108da8837f10140df484f8a565062425c6290f8115deab684bb222100160028576909300144ac4761800a1d82149c0050525211e0028cb0907700146c54823800a4a4a410c00529f9205e002963490230014b8b480b800a5fc23f3c0052df91f3e002913e8f630014ae64409800a10223acc005110d1d5600292a88e6f00146b74723800a4212374c00519b11b8e0028d688db7001478c46d1800a3ada359c0051d691ab60028d4a8d5300147eb469f800a35b233ac0051ad5190e0028d468c830014688463b800a345231ac0051b4518c60028e6e8c57001472d4625800a35d2309c0051ae1182e0028d648c1300146784603800a40422f6c00520bd173e002907e8b87001484345b7800a3f522d2c0051e6915e600290328ae300148174559800a34ba2aac0051a5514960028d308a3f0014758451d800a41e228bc00520f9)))) (q (q (ReplayFast.packedGroup 6 0x187408f80a302f2507c39840a382ae471c1588031078e15ac36480050a6a433c08c804306be05ec0518730823f1b9435740b3aa1e00c41e3974b241615ac002853505621b2400d83f9015e02cc8d3924081675d2c16292eb07f200c41e3920b057a010c36b899b09420c0c219802302f605e41ab90cf023102be0ab86610ff1006e162815700860fec8e48097086a02c4048860707ad0016ba581572872543c0df82c5000a19840578e232416158c20680b307f6472400d83d68167055c2d982c505820af41588322815f0ac40ab82bd075e00c48d6866105820b142a9974b015e0c8c0ab86610e8e14ec05383df1e2a142c1db8955094902be0ab82bd058200c40218011015e02445dd80b312c60f5a057c2c1177602ba002c15f002206fc162803128725d2c0ab8043000a1c54aa78e5507ae0bd416282c1057a0ac47118563081a0fec30385bd2392024404b957906f100160df82bd02be0bcc008815724820014303861107ae04c4901400582ae06fc15882bd074e0044162974b07f6558c246848b16721914117811f022e00120afc1bf058200c4a1c8157070214b42d9920b0abe0e5c0af80af0edd0e5e0ab9338870306fc16282c1057a0ac4a1c974b02ae15242d98323a67254920dfc0312a1e50e4ba58157008606fc15f838106460e5c25585b30a931c44a3e44ab848649021cbc031235a0c8ca878043287206fc1c08459055a1c62191c043006250e4a8781bf07020c8c29d4381857657ac244915902660fec27f8547015a4844011867b1776482c2df43238956543ca1c81bf0576412415681570e2a0e6c296954f072e0e041c2837d064615242d9861d2dda03dc09e840f09d6581c23846658b6e17b42e7960708b51526156920b0bc25caa1cbc52d037e0ab415d803102ae010c1cb85b324160734ab044ab837e0ab4a87943902ae010c36d85490a5a11649a483970b6612ac1c387010cca0dec3b747018e2250e42b282ad0d921e5c1c1876e89570ab4a1c85490a5a055c0219349072e16cc2b286c90576482c0e687112a1e41243af91450a5a12ac3808ade8ebf25842a4470193920fda332c78710521e4a191c3d70e2215941914549a68e14ea0dfc0312872055c021875f037e1d2c33091ad0af2022c0ab874b075a0a4c5e18bad0a9211a45db454982ae1d2c1d6853b09da12243a786d70d42494439041bf8ebe1b6c018950f28725d2c0ab81bf23da199422c8135091e24442a4870124161c442af8565023e131c06f884704da0b62423c0772fae4aca3c9c5e10f2601da380c043091e52940ab86650db650e41eb96e70f0e0bcc11584c700ee03740bd811e8a93010c24780312872242426187010e1a03742a488468ccb00c4a87943902ae04bc244852d270a0fec26084c30a8e1c342b68a07015a045c3329748940f010c0118179219e045a4c5c50f29812556316895489571b6c255844917622ebc4c591250b222b824c5cbb50f2e48145cc898b0626531c5c544ab894612ac3168573177d25863c9878d12c1262e5d98a0708da2eaa0dfd1ed02ae3c54018950f07be46b4330875f05260eb40df85c30c6e2eb45e1845f08d22ec4bdf8bb6837f004490584a5037e0eda3afd1ed0ebe135c4c1c7152a9e52dc09a475f82ae1d2c2bc86bf130515e63af80110af1260e018874b235a055c3a586611349205e40b97ec8af318fc319857892d704f409d80f908e1258e24483fb277613fc296861115021d0a209c157050a104c77280f9130525864b0896b08be258a4c1c1570826128c772960707ed25f64c1897d131611b446c4983955a260c23388d6955b118422f88e28f3f18dc3cf4aa58712045c4784aa3820a425a4fbc30d062627da0b6c5af02aa05b248bc43909061052188d3b10f7a48cc188472f8b4a16b620780110b57120c27044a78a0a0354255437180f6001e20184490a0611e43db87bd1082545c874891709b616ac2d690fd208e129c1b880070e5d2a8600880149537010c8f6935d0362005254cc741180d2a560318457025614dc0e194e69527112491a90ae9523106c5e94a8f8d7e2efc8838c20951b0f24265850f08924c745fb841b180122560f688950e09220e6de85f109ca0052400c1e70a3a081c881851e8af7220c1fd456182de28c418c4087810e558a17bc7110759064617b815b0ac207542bd880103212a162b98e1689eb13d437093e494c716a431086c491074ef454084f689271704123849d0e4a0eb4bce888314c50e4e33d849315020e4c27b4a8189265eaa53fc67f0b7e323a53dc47f26462d1253bcd992b3239b2023c5a9008d29968d996b2941b1b5cb8949bf83f615e242acf0110aa3ca2023c623008d25462d486211ab522ee9cf95a690c707ec53b4853922609f4783480980560aa6106855b12a201ea00ac01502f908ee242806a802b005411d92170552202432e868b25fa1b6c4c988498e46120c2f64809802a2fd411dc23b00291b462d280d509c108ee11d813b02ae08cc0ab813d110e041c28d804f27621ef49199529029508ee32e823b0fae1b4424184008477055c11d47d7804e4ec43dd93ad081d19764df86a8887b12ac2418410876b02fc50643118a3649e2150c07b2472185a12cc10108e107c60fb81f1060100560be801502dd014e17e87b50c2d005602980150062080e61d85b2802b) (q (ReplayFast.packedGroup 6 0x1d2c78385f10c5e080c78e844b075a247c103876b1856214a103c74b123e112c88185d70bc617841fd87f508361d9c88984f3011d080e90b8f070c5e17c436d910d0d22073c3a58c432206132c3968741165217848559453163a2c94a90858b165907de18c829109c107ae195808c83c35e744b441dba7821d240e6c383011d071e77a8ef3184a3ba20dfc55d159a0f420d4cbc5009604d464041a5910638aa0bdc1b903b62ae412a8ae282bf1b5c3cc86df2f55042638f8a50814713241fd4095880626b2024d521115e4bea018c99d2d650036119800503520124ba5800d006213144cb4031808600342a7815f002200c4ba58005086e5e3c1d88667102205f42d2851b040e01e4a2f894d0f7e11dc27590df025e0774a6184290c7a08c4956844306321aac04a400d82be13140068011000a10dc0be84710b4a146c23f820728bd0036008800d2e960014a69807312d605ec03c87b7108211c4207969509d501260248015035208cc0ab802d0db6042405184e10b4a189c3f8839109ae1c549ba85b2814704240248015014654cc1198005005a1b6c26284e1273e01f46aa8318832b15cc4e0410982be08ca051c23302ae05bc11981a900925d2c039896b002a001426284e108e204241f280a3081d0426270803100e625ac021919d02e252bc498840e8093012401686db002a044c07b8233000a5d2c1f2815f098a103c27084710147581c2758b4103b21692024c233233a08cc00281a901ee00b436d8015022612ec0248073251e001421f974b0d4e12d407b815702b60fec084829480930054018919d034a055c0ca8553000a0054220843f2e9601cc0df856301461a140b7804907261992024c637009106fe0ab81950ec20c640b7807b244a1efcaf78722835308cc01686db0352005479f813a835308cc01686db035204ec00880312e9600148f18645021e199c54d82f4835300b436d94a7027502562d781e1268a0bbc0a980952c16064a0cac1ed137d05ee0398665040e104a0adc6a707b902be2f782f7169101164618e23087e23bc1dc892310d500b6119802d060a011418c802f015e057c0bd81a502b6169420781d909c1056e00284c5005e44e40ab88c311de0ee40ad822b03290696021800d2aae0f940b8417b8632057c913817b002213820bdc62d05a2103a086d5c107e102be0178005221a02bc8f184bb22723da443e40af82ae080a022c02d063204341828045015e04840ab8305154221da022c02f2272010c0ab8005060a478c886811b2666440c13680150762199c29a92410a9e44749168045261e071c2898344821b055c0f39103012707dc0f58284805b0c140b0802d046600540028157008600441d896a5223a089cb379103245a02bc090828c805b08cc0028157012652948f1802d097e020c136830502c20014b52810d05b105b628784ea821b0beca7d876e8127055c0498005027605b42d2804300625d2c0b7843f088200441828161044a04ec0828109021a0ee40b887b082db0414015820f0f7e465c3f290df0ab600ac0b6414d805653d2084c0112586184c292922504b902be08281090a3d024e0f981fd0509019e326823f1136023c9da804b025a33ca032c495025e043c99a83fa803716bc597847f2e4d001e8ca88c6800b010c0188005000e006c8f19453220647b4a5381790046037408d401b8036154ca1c401b800e482c00281570036147c2b888010a3a18dc0e640498b5e466200dc01b0c3e001c90585a502be04ec0df813c80374fcc0578007241600c40ab832300360bac1e3401b815e0c8c003920b02ae0f5c39c8b4f27e6006c002803107f216ec1e3856b034a14041c0815707ae010c02480652c2256442c1835e8093055c1eb8739008657acba580490f2e1b9c4cd959102ae0464bf9806704ba0a14b05824b06be59fc0d440678b4a20ec3b44049870e019c04980ad25be077409197f3107605ec0a687d50f721f1403c804880cf010c018818500cd0e060ab801b000e02bc90583d700620f1c2b580432bd65d2c35a90fb13550de631b85a4834b010caf5974b15ee506c0d2960b135643ec1af4323800e482c0ab83d7000a2d3c29e93f3015e001c00d974b008657ac57b960b064622f40d2835f29861844a0d435f82325fcc55441a58b760fe430681a5015a13da191c0312e96001c05783c70ad6158c64442ebadb20f5a0e6c81112ba01e20dfd0c12166200a0bdc63122e23b3a0afc15702dd02be00280148147055c30995c10dc60fc4292825d040e08dc4a44049a91218aa003c0310782001400a91ed0036010c1f280490a9e04bc003404982ae001400d91ed002a0044024883d04520f9401880430fa6028c05740b38166279c5ae846d16a502ce05989e508ce2d62059c46108be27ba057c96b023229b4535846108be26d41758a708093010c8f196d70091001e00a80110be2055c29a8459026a5b5c114883d015e055c059864106da18ec1e5832508160f6c1808107000e200a059c5af02ae02cc3cf85710aaa3b942ac83f709460a14083837081670004015851f080223b428840af8b6e17b42e7851316b5028e05689892421006e00d82c10562055c0e68031014a25c200dc005002a4d7490582c505820ac4002974b0062055ca8783c7209215ac29a86c900360fe4975813f015e0f5c05987890efe) (ReplayFast.packedGroup 6 0x101418e409f813e04a2271c3e309b712242bd839314fe136a26fc48923a63d4c214933689b7484450182bd0e8512aeb2489a687df0fbc16344a59d5636a474385431d910c1e3798adb15a60c1c57544a383722a5a250c2e1064e01da246c5af235d122e37582f484b304ec12c817c86e70dcc19a82f2889f3bd40828e50887f02fc77a443583e6402a1f8c00d093d0e0e00685c1083e0fc447d8daf000a4a3c21a90ab089e0e0c0068651087e0e446e2444f839e36ac6d08a61297910fe280928f0c3e10fc6d943f1801a36bc20f84351c32113c32585310a5e06941f88e2e889f381c71b83910d7e257c883897888830fe48c98a8109fd10fe07c802b03fe4a5c03d4383801a381c47d841f1c1210d41c18e00886b013c43a94452cde02c4b8f44338d42309a217c62108e9104e37f868f121510063b28ebc87cf0ecc20193a287bb13446ca43d99b72581c6d743d59b9a3c74b038e0a854711246dc4137828636c4002804f07c633ec64595c1288a0f9c8eb805b0caa19441ee83d928ea110421f939f01ca449c22a9563091a13c425a84b3056245d404882a3026e1be41ea43dd8ba60f721f3c3e30286511420083fb08420f8c2e9947508520f9a200c14307c6511467d83f9085e0f741f39474879707b41e543e788aa5e3c43343ddab82157c7a888670b0219dc44582bb00d204d20a1c0050c8e24342da90dd15ea0f740a183e31916511448381cf085e0f9c24d866908aa0ac436497f3023229621f3c3e3288a10bc24695372f02357a0a1c3dd0c8e16d457a90dd1b620f9c246848b07ee48a40a1932501ee30e4624960718a90fde86e85b5121a191c00289291216296c2f343e787ba36c400283e71b2e36946d08da707e303f4b0343e787ba437409f97bd0b6a191c5ed86df0f860f9c323890b27aa24a43bb877328a90f9e0f383dd1a324374bde84770c8e16d46d88dbf17b61cac1f38001001201ec3db90b510825a046e7850f2b090f9e5ed872b07ce0fc470a96071ba50fc628494e90f6e1ef44209233052a373c093930b09bd0f9e4a68e150a1e0a521eed65321ba16d44868647000a310c48188fb0a6e1ffc1ee808b01d20f9c37f890b0daa1c4c30a8225006e4e6a1f3c64714ea0ef48d843dd9206140448690dd1886125c23b86470b6a170401c83dd14ea29ccb188c4907cb1cac14a43dd802e191c2da965321ba13241e343d798ca312c630862908e905768a384c082b7110421f815b25660574b4643d18e5658c21e5c1f31bdd0ede396832287531cb430f82cc872f07bc2d7888521410e563968aec870742ac4ba437f9bb204bca0d837f011e520412243818582012c5e2435f8ae6256a1a2cdd90dc2506a195c1332b850c8e20384490ae64b2c41a8833112621c426d84e307ea048c903860084bb099410b825c813b04bc6ec976f013a023a17dc495025e13ea17bc74b0dd618cc35f86c313210bd60fd91b522650bbe11b85b105d7225400588a485a3194492441cd8e8604cc0e642cd933225ec20d89a8853f3794bd08e2c8523193c13e401b85e2006a146c8b70ece150428681b9206d088600f8d350752074c951834325c906ae46181aa82e30f8c027803702e23f0a103c99f1e29028e717901d20da150c84a402d80aa0312002c0a300220054103805b000a529408887db091e1784bbe80e526d100160518011002a485c1019111000a12d425d802d157a1ba4292860923a62a0c305402d8406028c00882070c3e485c110802d03ee05ba110c0a30279081e0518011002a44441038221000a12d490b8c9d01ca00443d8816e840f028c0088015040e0014220843f222212fc90b8203060a17bc2f5855f0ad24af4b23828d108d00160518011002a00d4a2980050782157c2b283e92b82343420683fb0bb6440a103c0a300225dfc00a40e5ab825dc2051c035242e080c182910d01020f9c88181cf15ba0a44a29829f2602019449e80a301ca108c2f385370b6a081c166808f158a0b64b5e8b1681cb0c142eb865107f60eb4072429f8522514c88180350102080c182829f0bae0fec25a811a853f00d4040829128a6080c18284230976046a051c5dd0bc612fc051415d803e05745e2429588062a4a148d1030bb60fec01a80810bc2108c25885e515ba485c1f3910d039e080c182829115ea58c4273811b00d2030cbff873d2eb50a4610183052206176c1fd85e1084600d404084b10236440c2ed83fb006a02042f084230962080c182806501c214dc103808e840700d4aa68202851b030c34f807d053d080e01a86db01020f9c1018f2310da046c14690dd0db60f9c1018f230ca2108c90b8c4310da16d4148877717d62bd4653806885232f6cb18886e851b1b6c1f382031e461944211924910da443401a92170d22073c621910301023c1c103808d089e023c489804d2d7a5f8c2c280e107f6176c58b42078ca2492443680350102485c1039481011657e4122801d057e0ad408d80f507f225b2103d339011231c45e280dd0346008a101c74b0db6440c01a8081221a485c0e786910406081c78e828d0c8e175c2f185e10e820feca2987f5096a548420d90510a061572146c207221a485c34881cf0e960eb4429891f05ae09b61c18744840f1b6c8868035242e1a440e7874b01020e541d6820704bb552408d42038db6443490b8691039e))) (q (ReplayFast.packedGroup 6 0xf2c10c8e0b05e6185c6ec85f4879705845b49572872f0aec05083971b790d2e6d88db50696086a1cac2bb014236f41ca8db5072f20e4912439584660aec1c1c53721b502866d88233014236d432a802b057601a40b081fd21b6069462e8c611c1e018c08382192ae607cc118807b0f7e437c29b9141292a58f2050c02b057608cc0b0824703fe050c0d28e39014220e403d87bf234a575c6d842bb846607f46e182bb04110c8e6d88db50bae0d2c10d956309a10b360b081cf0222367c0f98691157d02be6d881110bde1c746cf81c52f3a02ba15dc23303fa01a486d86552ae214aca1682bb059a3c8c78e872d0c525f6c44c91010ed90b3615d823321b614acab881fd285a195408887951eae0b344348da6859b00ac119865500c6058410c957304621e545dd957121b63d5c2a982bb084214ac0f992ef0fda1f8c9bf81af07722b741de95411bc2219405942bb846655c40fe80690222111c7078e390f2a086435f81f31eae11cc06289ee841301f46da406980d208ca09bc3e3083901a609b8209060a07f415d806906565bcc17981a51bb25e1c6d792090f6d01a615d865523ae07f4031858521b614046d881370412251c03487410a6e0b34046823106460e0c70d8e392c6e11246d795630b4e11cc8a087f31b010e0e118820906d63874b448aa286d71cb4314838d178e098c5bc43239e8a38c470b8a850c521014a6242cd802e46b41668f451c622a14b9942cd8072005c12380c31b620f5c16682e50f9a36ba172d56322a24e7c42683c6859b386c71c86bf080611cc4d64069826e07f415d9571034a5e1c3de90e90caa475c12380c31b620414104802b05ca54bc16686e70bce154c1918c611c3601a4b1b8dae86471efc86f87e502aa450a172c7b7105a38c470b88a72af65a22166c5a72f0e1edca8b8db8857704dc6d881051b6a48940fe8dc2826f044431a813703fb24340a14137822236c46d5813721b61954031850123ae16146d0857303fa14bc6d68629071a2a3a0fec1111b42369c4a392cb064611d441785f70be64354ac64137822236ac6d8830502c236d40e78a6103fa0e2431681371b4e0b341d68ab3061e086a09bc1111b5636d43168a61039e132c09b8da10ae60aec3288dad0e820eb41ca42bb957e2b9c58f94af0b0a2b5c15782bb2ff50b363288225157d086e6da814303c2175c10d82e51b620b34718851507f60e5c20d8383091e14da166cdb50286086c1728111059a369c396874112de53ac48242cd843636d40a182e51b620d341e581a50a420dac396874105990f2e0f0821b1b6a050c2eb82e51b62079c03c87bd2466558c6d795e906d50b961a68e3902221fc46d6421b83c2175c0a18db50222434c1e58e3927a60b9410d8a16879707842eb93d303c236c42eb90d30706106c0a181a50a420e5e4b294eb11f107860f08422869b18fc3168e3886970e44595821b1c710c3e6d880f7061e0694083837a861f4f4c2ee884e83c30dec0a181e10a5606946d88db5020e0c3c1c8863f1dbe4a0a187c1e11b6236d40a1852b022238e4316821b2f3a297a0f0cdb102860c3c71c8db50c5a0b9410d81e0861f050c6da8db107220d34718850f0c7e1d04187834a869b36d46d88391028618bc3a0830f0a4e0d2e9418bb6861f441c1d6834b0b910b966da83ad0437087c03e8dfe82d31b5c87141438c8e16d40b485e70436050a0b4c11102864b4c2da816927a626c410dc5b50c8e240c41f964b10ea58c20b4c2e5028636c4969816909a22a2c32385b515ea437439f821b0bca0c3c1d782ab26ad0c3e9698db109a2191c2da8af51b6a5a9c3ae81cf07960c3a10dc5d90c8e242c10f81cf04350b960a18db125a605a42688a8b2f3a0eb44784169828636c49698daf0c8e16d457a8111185e0fec6858da50a3603f41a6852f0e7205a49ad82e5023e179438989b1150e367a1a6c1431b624b4c6d781111a16369407e85b50c8e36d42ec8dad072218fc35f8bc315560eb41a694eb0bd50a062da828086f704446ca436b902638ca141d2d32ed905fe179812d06f6023a088c36b0b82044488184f1042e36c45fa8139072d044608880c3006a36c4006817f09e255c403182830c9e08fc44884232d5a0c76a8a8bed20920f1a141cdb1001a13c45188035010217041418423097612c44c783fa850736c4006831d09e255c448f80350102045451883ed267a0fac0888283018a05fc88185c1083609c426d89470e6212fc16c44f1822236d2273ca0d2a6d0a0eba18f0682230444141910d1b6504466d8800d09e2044427380330236091c621839689e30a0ca538db2872f37046de8db71b7202742d795e71b7d04466d8800d072e31e42738033294e04446d780f71b8236dc6e285af05e218e2273c2831b650e5e6d8800d048e00d418e83e3267a0e5c01c81eb011a59bc5e2935d0a560e4c16182af14fe34b21cbcdc31b6200341f18db9114e20d4449870486d700146e0431d8aee36c420f800c85070c74002816105050c766de80051b8236c418e9111021e36bc1b583971b890dae6d8831d2222043c07b8233048e310c6dc83d903b236fc5458dc2863b00140b082472a7104060838e44818306dc0dc8f9c817706dc0dc8fee813f009ca3787bb22fe1edc85a810103722d1c8e587e9018202ec004803d23c20dac3e8809e8253) (q (ReplayFast.packedGroup 6 0x38e40888dab03f638c428686bf02ca5aa449f416596c622bc3a94153820202bc01280131b620034327808d27be005c02581531c3638e4718851508b2112435f91ad17f25aa45e841539b620034057864f27be42ac04680170202009400991ad02a638cc54285270d7e2f84b548c0a82a736c400693df011a012c0128101015e193c8558459011e187c0a98e1d0ae611245468bce82a736c439680250202003405793df0c9e1d04046804b002e1afc22c91ad05463022080d571046502be11980252ae2018c0578e3315ba01a470b8e310b0a18cc35f8573184222648808f57117a2e5458f8c1902ca37e2057c42300c655c4012801302222b744a38069285a16140579101220e22bc3659521117a46b413f82b1002e31c4aa7822c815f02bc70e81e91c3502be217890f1c7101a62118add048e030c0319571047e226cb56808f002e0c72000c8ed00020dc2012c0691b62009400640a587e60c0a012cadd004901a66d8800d014a52fc03440a59b6200345458dc480d3018c327823f011e1d2c211803189d201a2012c013012e36c408881a5004a02940188da11c36040405792491c3902be375862305e900c60528063015e06943758013022216140188dab10a215cc35f814385ee308c34c8c20806306946e18623006102be0d280a506564d740318111084614bc71c8dad18c6319441c81fb058e16142b988090c4207046ff8aa70462518c8f9808e814b018c00980a5249238da052c0131c6a38642c29498804b004c04b865721560294b5480251c3225d471a40258cae187c0d28111004a02bc6d580311c7102be08880af1b5a15cc35f86eb016b2f844578be2815f187c41c81fb006215cc40490b7126237fc8af82112f122f8a018c839091500966d881111b42386c70e810103f612340188025086e0f02052c6570026025c0d28db102220d146d780a51c32368470d8e1d03f629945a240a59b62195c1a28daf0026025c0d28111076602bc6d48dab1b5a16bc05240af8026025c0d28db10cae0d146d780fd215604440578e35144215cc08c8a9c815f0ecc6d88013012e069432b83451b5e03f430f935d0b5e07ec1c98a7f039a484427e8123025238e43758a7b208644ca052c40514f5025eab895490a56193c26d406987f654542dd8582802702d40578db1001a025c0348215028606946da821f03ce029400981b51c61004e40187bf21be46943db90cd00264c6478e862d2c7102966d8800d012e01a410a81431b6a04446d58da71916029205ac0af1b62003404b8069042a050c0d28db5043e044418781531b56367c31683890436146c328852f153e02d408e4153815e36c4006809700d208540a181a50222087c187834b0a5e02d46d7847f03ce100205ac12f1dc2506a04bc09700d301a46d9409786f6025c6da80b5046e02bc6d8800d028606940f688030f7e437c86681531b6200340a1920b191615a401b94e511d25d34690925b232a45b459a89df08ce2cc205acdb1001a02d40578097028606946da81111b5607b4200847f050636ba05ac0af1b62003404b8143034a36d408880b51b5638c40f681b588f2100205ac0af1b62003404b8143034a36d4088920b191610dc05a8da71c2e2a1431682ee816b22b4052c1110afe368204bcdb1001a195476d80af036a436c29b81fd034a018c123811101861e949058c8b0ad24fa4373870b0f161c4c21b950d0b4e09fc17981c303c20ecc104840504ea30cc6d382c7258211e402580a5012e02d4091970e84eb169c0578db1001a07f40d2810704ea5abc62b95b708ae574a104c1a5022236ac34683e71c6107866d8800d191636e20dacdb1001a195412381fd21b6018c225852f1db64d743248add0b0a030c3d2920b0ad245bcac082c718ca3184b9a8c4a832318a433140af9b6200340579571015e064410a80692b150646057819100d2562c18281b4832336c400680af0caa01a40c880af1b62003432a8069022207f486d852b285a07846cd96df08fa37e4396862916f107866d8800d015e436c32a81d58b0e1e920dacdb1001a195443c86b1188d06466ff8c6510f102be6da8db1001a050c0da834d00d204440578d9b1bfe203c6fe40af836a36c400681430222482c3b18e230ad200dc5e68b33251e02bc20d81d5273e14fcab1979d07ba045c10d81911b1907560da8db1001a050c6da81110d7630cc19181ed127102be6d8800d16662f3401b85691916388c3b1920b1b6a050c1a6811103c21ac42f492c1015e17bc0ea85b91866093408295d5155106d66d8800d028636d403486510a621c445ee8137036a482c2b48b3319c106d60888d9b1bfa37cc0b0c62d0b62028611b857305d501a603480a105a208ca034c23301421944034816102220e5c6da8143036a383c3168225059906d6050871304120aec1198397028606940158db503fe20e403d87b7014236c432892251c6225340da84370aa60efc2f383e30b4e545c70d43978466028403481610ca207f46db839580c61c4c10c94ff07460e5cb91420984660284328806902c204446cf81fd0e260e54104821929fe0e8cb918063072f3b6c2dc81d105d2423a104c11103fa08246d54395822208cc05081fd1b5614bcbf0820881430dec0f98233072a0e5c6da80630142195456e832b057636f441c802b00d201ec3df923921be) (ReplayFast.packedGroup 6 0x65c097808f050a18c4359823103de003431b81b91e364a020e2c49503ba4b4c0cb812f00e6023c1218817038a4d746ec88751a8a48441f4867b126e0cf491641c580aa070e006813c834f0d04923419781c6065c00a812f1121065e097808f047e56440258017092a475400e82730656069c04e918b01ee03d4027803902ae00041fd83f32f760bcc8c9874306820cd419d8445242245b4062866d14fe482c1e386c32ef20bb43a781af087e06ec013805d0f5a1eac3dc882d03864faca278196838710d482c41bb9d5e3a2c2a18ecc81c737646a280e303750706368813c8377462c089812f092a05fc07a41b58cf629fa0d2c21724290596a9b85e6818f0314b9b96d517da0ae415580c682a755242958489231228d206cd167238500f690284d28077156c06c89a2801707ec01382ff24fe002c01e803b03764fb40ef836904710516014879e825304a451f8137947a163c52041298bfa11b42308bfe82231d143a740b59f0a215a050c02700f356648b282fc809307ec246404782460c42007c65523ad000eb3786d9011900060078dbd06f6011c02480011b6a36fc23c800310f636ca001c0491b7e00046da8233000600dc59b8aef0aa636e431b80138766100c431400f808e16bc61b8c350002004c119837b0252000c0248db100f236bcab185bb0142003c621807c8143000431b8db480fb553c089870922a2026498e872880f301246df80011b6a08cc9fd87b70f7a56749198db92bd20f8cb4c8dc48027004c6e080011b6a370c11981d900fa36cc0b88db8801f08cc6d895630b4e000c00080130222003c44492392da201e2007c5cb0b9a154c3738b37077e2424117841b1281000e0018013001e02842d88e348143003c00185a91b85003e0018dc3001e0dec05a862d0141003e6dc823300060124000804f07c651142148455016215ba001c0011b6a011c61a837b026e36c400681290092000c00784d11b5e01e43db8841028a230c1f183d91b7d051602495c118965a5462b400f826e30dc4cb4003826e36c41bd81290002004c08881cf0006265c35c86730d6a310411490f72e89000e02484d11b5e01e43df87b70fca42d46df9681001e000c4bb4137886e0dec0948db1026e25346de4137809236fa094c001038904061be80eb026902f6334971080ff04bc05e404986f6011c0fd804900fe011c6d8800d00022a2c51081011c0a38b431b83910d7e04a414f910718d104a6a788422820336c4006804900fe2a2c51080470222041c05a8637092604a44c68101040a24ea080c1291b62003420d81008253011c6d88107016a0124006807f1516124c0888937040a23ca080c0b5009236c4006807f1516011c31b8107092604444a0820511fd02d60008db4809301fc6d8800d0a564f4c024946b026d012603f8db1001a4f4c2dd81290092122429580130202016c30280b509ee280c26f916d095603140a1c52b25f60d543ab41299b6231e4006407f800236d46e18db100fe134403c87bf112636c4006804717ae36cc0b887051b7101fe0238db117ae189c2d4807f001a04a43df91970b9a1b9c8698143008e16a42e58553002636cc42c8b36828714acb4b41299b620034a748079034a03dc295871b09f213d4a0d407f80fe36c4023800d0a5614bc24981a480ff36c4023800d00fe0694a7487bf0f6e465c416814321865dac2a981451f860f8c7058129258e36bc22284f8828736c40d294e90f7e207c8cb96cd008e000400981111c1e18dc10082cf07121bcc19896631bfa06bc1478553006e1362080cdb12a92003203fcdb12da20004009811104565c546d8800d000201fa05ac2b1057a0b049ed964e80ff14acaa4812f28365204ba3808e808f004c6e0403187c65d7a000c01300023702015c64f00d10096bdd80630c9e08fc2118031011d00061198add008e36f40a180b5000201fc0a9802518be316c70d847d041a00ac1b8402582a6000403f804704660094123864f047e5ab406184230a6e4ed414881af0202562a0a9c0b5028604446d08dab1b6208fc0478123113600e4134407f822220e46ca400180fe20e4000407f828602d41198111186630bc6d08dab0c9e08fc13c82110b5e367caf38db0800336c40238233004a0004327807f029b14dc211400183f616bc0a180b518be316c0008e1a80ff08cc32b82470186050c2848025047e5ab4033807f04f1050e05a8047046600940888da718aa315c7188e270c9e08fc6d881070846140429b93b5052209ec0d781011bf2019c03fc2111b5e01fc1ea410183f600ac2ad8693029902d60238063004a17c4441858502022a1431081531c661bac0a18e330d7e02d20a9c2330c42195c4d04143802638cc37585190d7e047cb548142823f30344578c0a820336e40238883015f11e44a9404782a608fc0808013015e19640b28231004a04440238da711422b746d0404782a608fc0808013015e19640b2826b04ca00943d382310c3e07ec0da8add023e07045a586e72266220442280472f0a385a0e0cf451142387208fc899115e54842608909023e0d6403b8db6836b054c11f8101002602bc32c816504d6099401296a9127e07ec3d38add2d0a251c06290b70166387425c8b4a82cb054c0578265047e04040888dab1c7207ec35f8943015e054c11f8101002600943d3826504d6))))) (q (q (q (ReplayFast.packedGroup 6 0x749d383f3011200e4ab184210776020425c8add2a4208bc3a38099000216fc33982c7073e518c13d874f04fa079c21f81af0376009c91f805c81cf54447e74021832e108c29b956308420eec04c802101ce1b4c0114021825608bc04c8063032e108c29b956303d2023424784bb08420eec1dc84b915ba1614a90874701e600840c682b30102018c0e281112cfa34d4131874d062a5ba20e2c15700023c8c227843f03890636a90839f28c60d6c1d28b16813308bc32a90db2a8e065c0c6812b013208cc29b87950772557a0c8c499255d026604c819115ba3ba204cc90d0caa065c0c680990e82018c86d85372ac65a6c0c88223048e030c0ab80c500020f2498e915103aa2134172950b002e079c046823104c208e421f8fed0a863eb211cc74104723eaca3893aa8473101411c8fa70ae618a4a5942398792071a111c23d1a09064686d8197031a026429b81230a021954486815700022b740ea8191004e088c243810510aa426c78b4191831a065c56e931d21b6026429b865503aa091c0618157018a018c48695632d365dfc3a08501000202fc0dd819100c2361c74d8ea91d5a0b941b5978a832300fc0c88ec508921afc20183ce84470004111938d20b1088e75c8000843716242ca8a44813355c411795470caa2434031824701862b742c2821b07720264002812125fe0fe42644099aae2063409581970caa2434117806300420264b46866708860ec41ce82c70d82076c18d421b831a065c56e931d121a018c2c28005048e030cab8865502ae482c488821b0032007406e80e9078e023474e9251109a5eb435a8cdd1551086e0c68197045e2b7498e890d00c616140028247018655c486d865504360f1c090801725fe02341fc93b90bce09843c28b16843724440028223109906360cb808b003a005c998818d02fe428c076418d831a086c32a96f71176557a10dc22f0caa022c02582330705063611786550116012c1198219003a24340318875011e055c00082b304361c7411c818d03a209fc19b847a831b1ad43a0801f002e0b5ca438347031908f66558cf9184a340211ccf451ac2364c0778d8284371ad411786550116012c1198219003a023cae3971b04ce086a119c90d02ae0e5464897230e260e8cbd69706845f08f4096808e844731dc09086b511e9086e0888ccc8413009c87540318062025a0fec569039d00ce0fe8032810b020467f8084840308fc14841fd813a5d4208cc0db023106ce27281b18362036c0c580010266023c04580170106020408d825d0336529c1118349018a073c0d98f3b1e22146c10041b3831604cc04780db0116005c041808104ba046ca5381cf0362000443a823103360d241a78355067a03140fe851b03663bdc100c93303c106ce46888e5119e234c46486f10dd606cc41541fd85323c9c77f91732c0506c606d818b000204cc04782310116005c0418081023609740cd94a7044600e47728ef11dc606cc01491852c05066ea538223017e1f24b7d81451dc504ce000818b01b604cc05f819b0846187c00291112df6046ca53803b1dc5066e0008133017e3bb406d818b0a5e13b421f819b2222440c08d8355123e1d3c5fa94ea83370004297843f017e3b3c23f861f0836001488891032df603dc0f384a88267062c8888133018a00040c5935d01b6132c08d8305294e080c5fa803122060cf41aa834f069206c421181cf03fa514c1e292110e62247c34d8a1f0e962a2c3bd86c9055e09140cd820103722754102c45d13a5080606280011dca080481d9039204e1dd47f942018a3610ec1458a01105627e20cdca2913a2288c4fa81b9033617e43fb41fd88464d748b681fd09e6181442c83fa83fb199c02d84f70922110c34e82ed0f324c243e9865a8363036c08d818b22060d241aa803117ea0c1410194a7018a4d7429784ed09d20fec0fe978f10b21f4c2c181b121ee02243fa841b0c3507f6881956d28a6106c7f3891f03c213ba0f4c063227a16fc33986811b8d078647088d304ae23220d3c0a506b1062e04f81dd034e25fc0c541dd89ca03120d3c0db0a9506560dc8e68813f036c04f818b89ca000204fc1a71d9e01cc08c818b032a3bb423f809f1dca018cbdd8add087e009477485851de618a42b9889f154e1954778409f9926325c265809e832b015406281a700e604640c581dd1dca018c56e8ee9004a16140ca8ef283bb07b482c84190f75069e06d81a6838b055c96a41a789ca031400080bf00e6062cb5b40db80a202b60cb976c80ff408c1ba97e680a3014406d945b00fe090c99982fb032e125409783fb0c0e1104056918b01ea069c1b982f3067a03140e288cb11ca234c38388e0838b02fc000407f81b6090c028933300020bec9698197092a04bc1fd832f0c0e1104056918b01ea069c1b982f3021e0cf403f80c526ba484433686c30e9e10fc46540e3a6ba484206dc12f011d01fe778806583f6559a028c0e3038a4ccc24a81dd025e0144048888b00960fa48b6956c80a312540cb92d3038a0fec2dd8187025e4754139824300a2079c042810f0db60bcc0fc807f01ea202c01084dc80a304f40cb92d32666221c028837902dd014624a81c5065e506c29e83fb0c0e5d841208243266604bc062818703ba475413989ed143201941f493e5089a014492a833f0666036a0e2c1c525a6) (q (ReplayFast.packedGroup 6 0x55c460e834101ea125c439897c800f008432b80e90846055c0c6806315ba1614003812881db008432b842302ae06340318099048e030c56e858501d2440c0949195019e05fc076808f04f60e1c1ce87910ce219cc2df83fb01c247fc4e0858f138903b6010801d2ae2022409080ec8253055c13f879110fe088a074c1e7019e00e456e80630b0a008432b84230a02065c4a38247018655c40c68099045e055c074808f025205cc13e81af03760b1cb8382e904661a2c8888a6f01c21e5c1fd86dd03b508ce000823d041208cc0808e84847b00040f48233804e206c02e41e9800207a4252420988920254517858f145907a673f81c5805207d20ddc157056658a410881d082e716141d1879128ae088a094c15710fe465413e40e995ba018c2c280210cae055c13080c5119223842c888de81bb0cf40bf40cf95ba008432b9571032e02640678157011a08c4074817f01ba28c44cd812904c60984062814d1d3a04844db89c3138e26cc4dc836305a60c3483d8824825328c4046808b15ba018c2c280210cae108c12380c32ae2065c0c68099045e2a5415986b52c5231dc0f4826707f6038455440dd81d202341188add00c616140109571032e02640ab80dd018a053409440dd8116444401a80e101ba008c99683fa825308b474e8121136a270435285731b0d03a604682310116048c56e80630b0a008432b84230a02065c4a39571031a0264117815700021a2c07480f701c203140a683fb017a07a442c94632bc603cc0d78261144e02cc3ec8aca8203227476240f3837605cc4ec8597147903a6010808d04622b7403185850cae108c0cb809902ae03a40798785018a053411140f380420e8c0458657048e030c0cb818d045e018cbd682c7059203cc0c684990202076c1ad82df0f2d03ce04c819715ba008432b808d046203a44a583a304fe0c1403185852ae21d2c1fd95e310b20f1c00c80f3067204a20a6c001017e0712094c157018a00041238129029a0716a38891b1dde2284774414d829a06ee52189db0b1a28fa0a6c14d054e209c402817313f61a5c51141738b1216444eb414d95ca282a094c0bf11ba2382074c02107461a2c046808b15ba018c2c286570846065c4a39571031a02641178157232a0984074835702020fec0f494632aee000438187850e1e16fc33f8547088602cc56580bf029a452c25281290b8e23820a6c9bd1376117c4e240e98116063404c822f00c6055c16d81e903a20fec01b817301d2008a08fc50308f2082205bc05d017e3bba023c50f03c900860cb80210c9e00ac0a64021804208bc0cb8add128e011c0e287470132055c000811f0466143429b81bb0e5a02dc35f8c7483773fa47e697b71fbd02de05b850d0e5a2fec12081bb118a11844468fc6846714340ab8001017e14dc35f809518ea1cb4834825d20e1047e0318add0b0a011c0e281970132055c0008537023e02fc293823d0a4e055c00080bf00c6161435f823304d215cc7a142698d7e149c836825d8dd6265211ed065211a1afc2b982339ffe28ca08fc5371fb63f247f18fe50dd6146435f8573023d011e56e81971e8a0714010809900c6055c0008585128e3d2c0238233017e143c29b823d0d1628c406287251e4605fc51c8a01220624f413889f68467251c7e78f45089214dc7f085032235011e0e281971e8a3d2c4a3822f0e8e02640ab8001008e3cbc7f086831fd5011e7a286fd0a6e41ac2698107008d07160108197031a0264031815700025dfcab1969b04663d1412e81c51d9a3fb437e907484bb013c26a83e0847b3abc73c84490ae64b2420d8ba4838b065c4a38f452ac6169c30f8157000207147e784490ae61b1403592c9099a5cfa0e2c1971e8a055c00080bf0a1e0712119c02100c6558cb4d977f045e065c3a3809902ae2b74119823c84831cb42248a912de108ce120823284af031450e42418a1a149c7774233800208cca3881c4812b00fc04a42338d7e000456e83a904663f243ba85731f4e22f45f0841b181508ce1198000847b055c000944d0482009c11e42419d863b241db8eaa847b1afca2680632d36055c000823d212a3fa405f86fd12660904838423d8d7e5134031969b02ae000411e8fe3017e01e4499906d04833e14a588f4c847b51341d44233817e0716062893283771cb4b788a3b017e3f2a0c6c04b0256022a010c24701860084045801d002e108c0c681bb0e5212ec1e3418d81320084045801d031a108c0cb95630a6d06361fc85472ab603d2010c197013208bc0958021031a06ecab18423038a12f459b8157018a151c7ab80632d361d1c00085bf0ce25c1c119843f0447088c52389db0b26290a111c22313b2163c4ee42238b22166c52241c5aac6026494383cd166d0636010812b0132055c062818d0376558c11181c4847318a43198fe8846728242be41c5aac602640e280bd0d85088e00b95e3078d0716bbf9563013208bc04681e904c2098c11682ed06a2553a0ddc197029906360ab80210256065c031957301120534031822f032e1d1c04c95632efe108cb4d81e9017a1b0c0c68113073e4a1c2df867f08aa0f8416b8157018a00047a2843f0376232c56586fd2dc90636ab180bd0d86578c0bf84e7054a21741708b168043065c21185370976008400e93a702fe055c03181970256108c29b84bb0042) (ReplayFast.packedGroup 6 0x4f7c118820b02ae0004067d6930fbe268a065c62127be082c003832b060a447c031935d00c2091c06180cb0eaa0e744b440a380fa001c1958305223e028a065cb3f04c62e72051c5a5000e07e4051836d05f2109c1c684830c460bc42058b3f173a098c9ef40a383f216bc0038157000205540518439090610549ef823103be02e63f687e31345028e0aa81f90dda0bc49f687ef247a4a2409e409981ee020203ec061048e030ca5f800702ae5da45fa406785624bca010c7490dba2c8200ec0050275001e00e8247000e030c0ab8021013202e403380a310d61894003813d000e055c04c8067006e32bc0ab8099000e019ca56801d0772065c29d80c5110e51da033c067000e01f436d81f102ae000409d8a79063102e604c80070b590266010848f00ce001c03e82470186055c04c80e5027a482c36d800102764e3418c9485036e1eec8bf888700bd026602780a3047e530c12380070186570404c8021132e123c03e801d02ae14ec062926b2c9222bca1340a380ce001c0e04021800e2a8403e801d0e4a001c36d80210146170c28e86ef25cd008600e80070a0200848d040a3800e007429e8007003a01f436d85170ded019e003807d0db600740ab8001000a440c109977f02724bf42d2817d1326019a03ec07d0146226c08782172975028e0518007027502de359803b060101f6003807d015f4fd400a40a3815e028c003801102ae0004013801d048e030c26284d70b4a18cc52b8997296902be05180070022055c000801d09ae009c0be8a550b49019e24f863300cd028e039807d800e0704003807d032e00743e3408980e6070203ec007002900f639a85bd0c31007612380070186007400a864d047e5ab404c81970a6a055c44d94bf11221f4c3d4931d025a02bc044401d800e123c12380c3007a170400e80e50e5d00f6bbf8007007a070200ec01d000e0014329955f03aa1b6c0f8848f0e22131c07b8007000a170409d800702ae01f4443801d0a02000482c87bd2466052c09188750e5d01f6003813c807b001c09e848f07f616ec0ab8007018a091c061864d047e5ab44cb8099260e004400e8501032e0004443803d01461164435807d22a208b436d87cf0fce4724a42870d0f7a27c49198151070e0c7c13b94a313c1028e027888b0a9e048c4c186db0f9e1f9c0a59153290900f60039307027500760518197000e055c00e8113018a1b6c01e80b710ea037c0c68157018a04f412380c3016e018cae0839d02ae000405f88db11a62344287830d094e239438885ce816f055c000865d087a02fc28788da807b091c00380c3002208fc32687d3031a5ab4047839d025a03a200ec197048e001c0618157003a04ac01e823f0c9a226ca5f87d3128e5ab43d48457015f46541748986807b123c00e812b032e00f4031804f02ea20741fd403d800e065c0ab80010cba10f405f850f017100762478197000e21d439480f1003a10c444d803d0879028e9fa819e81330ac415e812b25d9022622b92ec80cf00ec1b64061821a120cb34861280a7022c047801704ca020a014d0952b3241b2010c12f011e08fc1a240078042195cab88197031a026403181570002091c0618add08461404003889b047e023cb568123073a019c10081af00c2022401480528113018400380210cae108c11f824701865ab4033808f0246226c01c85012ae2065c04c8157000202fc04481c51e7607947a040899dfe07947804061800e008432b823f048e030cb568067113600e456e809902ae000477480bf1e56071477d402980523f6c7d289a3218e5442014c0390a0207947d389a300521f943d980b680a73f2c7f181e51fb9001e0108add048e030cab88197031a026403181570002033c01c800701ee4444044805301da028c03080af1f963fa42a18fa8815f02bc7368fa1004e07d2057c0af038a399a057c027019607d47d380af1f55032e0fa8fa480c30264010957115ba033c01c800701ee4444031818d048e030c044805301da028c0ab819700c2032c2c2800101ea071442140f58cae0d7a065c15703d2041c8348bd7200901860308eab020e419a051c18d00c6091c061822f058e0084ab8865701ee4444a318e9c80c3000405186fd0949014e031818d004255c432b8423000e03dc88880cf00722b742c28501032e251c04c815700020acc3388673019616fc1fd847701ea02fc0298d5704123612029c053191a01842178c8480a7009c0838d5100a635fa07accfd1a02223c6764089874631dc1ce400780422b7412380c32ae2063404c806302ae000400380bf01ea047c1d180890739047e04c8add0042195c0038157000202fc07a9571032e03b4bd68cf519fa33e463686e703f6047a076c09915ba055c00080bf01ea091c061818d045e018c163812901d903d60ab800114623bc407a94708253008432b8add0132055c000946328e2246c07acee30eea3ba2076c1570042195c56e82470186065c0c68099045e03a4118814c81d309f413d97070459022667a8ce919fa31b42fd8d00800f018c0c680210cae091c061842315ba16140748129019e08bc07683a304f6022400386b505d20fba003c197019e0074010865701d203b41d1827b011203d42118157031a018c56e8585025246540b9800681eb076c90286df01e905ce01080cf003a2b7432b8197128e))) (q (ReplayFast.packedGroup 6 0xc60ab8001017e00942d485f1001e2b7401380f9006201d43dd87bd22fe48cc17f80390116048c188814b0a02149cbf0906f09b641aa018c1570002003c0138030804b009456e85a480a7003c07c81570002009c242927d024e034a014c1570002003c0f981b729924162012c1570002003c0138247004a00a406186e30bda00fc2db884901f2467c17f851d0f5a21ac3dc860303e64162014c157005208fc00e864f011e55240994029804a055c000800f004e014c3db87bb105a45fc03580f900520c44a9582fe80a700940ab8001001e009c03494dd00d500a60298157000200ac04b802880fb14ac244857a80d7055c0008fe92b323f2a034c06300a6001c0ab8001048e20d441b87a30f6a01a40618fe91f963f8c67e935d06560b1cbdd85851fd615cc31486bf0f82168c2a98b6d2b0222f488f97b9174d01a602981570002003c013800705fa247404b906c80a7132c029801d0b49014e7a38f2b02ae0004a88882f004a12149534025801e001c0ab80011f0200947cb86fd1d9d0096003845b1f02055c000800f004e009476780791f3100ee0038ecf02ae00047f18fdb2f823f22018c0f901b100ae4ac9090803b193c042400f80620074007889b002e00ac03e403180620074007823f011e048c44d8039121a52fc32796ad0076018c0038e61190e3aac73a930902823b0a018c01d001e226c00b823f011e193c00380672a9201f40c5400f806202640074031801e001401d8f470076003c00e800500624fd47a08157018a0004b7d9571000e3d241f58f1f0e8251343968a3b140a139cbdc8a4d071a0c4c50889ff06ee0eaa018c005006206ca007c03b1c9a007400796f30315003e00e90db0caa018c00381570002003c02381d500a63b147548e85293e39ca029c007003a018c32a90db001e011cab88501014601a41db801d21b6003c00380630caa011c034957102ae000473680bf00a5011e027887527be31c402380b12139014e3a080a30e5a18a405a97da801f003c0298e4e801f003c00e40539c8a007486d8501000e055c00080531d7639742428321024e39c2029c00702ae000466d80ef1cbd011e8fe969b02ca2a22020d4bf004900ee01d806b00a500ee0358047008200ec00e800702ae000475d8e5f08fe475c7548085113e3b12035c047003a0104aa4803b1c9501860038060808f010400e91d7003a01042658085010600ec00381570002028cab880690b52011c09180af011e08c405b4047803a001c01d80410996021404180a32ae2055c000806b1cb239740238ece80d700ec02084cb010a01a42d481570002121403580b880d339dc2878068817300ec72240b7800e055c00096bb1cb102be0938e71106239b2042c063000e08fc44d808f00962f02041c74b0996010401d801d0846251c28080690c461cb44b98a9880d3001c0ab80011cc639dcb438eac808301a400e864f010a020c32b80410e8200ec0038157000202bc7318e770df63ab2057c0010e5a2544736850d0d7e02fc63a841b04ad028e7328ecd1cf245e4757408595ba0072041c041003a195c02d803b00c6001c0ab8001190a39cc7a28083009e21d49ef966f00ce2b1cbd886bf2af202fc293941d2889020e01d8041003a193c76285a90cae3d14739861f0b82001c0ab8001215604047548e850ae6560c11888bd011e23dc35f80bf1489010600e80410a56195ca39864f0b82138a034c01d0cae00ec72840538076062c00e4041807600740c5801d0c9e195c01d800702ae00042d7805300d201040418e651d9a121444f408388060ecc01d800702ae00044a88e631cee29ec75f40698c9e016c0318007009e21d49ef966f18e2019cabc8a892139014e00e864f000e055c0008e5f1d8a3aec23f889f15ba3aa2020ce591cda3a9c756812701fa16a420388a910be411c757403b803a00ec518804100a6021432786570b82001c881821704e23be41f5811b00d20b6414e96a525f6019a034c6d7096e1c8405e83fa808328c402096231df101062e09111060a108c0038069023500ee00e85c10076108c04c8041002e0204034c4b109760fec5188069131d01060ab8041000101f600381a501050186046827d011e012cbf1403b8c3e055c01d80008083023411880b92c05007600e804100c201f404cc00717e901f61238561000e11c42d2807d027a4fd436d80df01d101f69fa86db0b4a082c30f81570c9a224444d94bf0246005c04c84d70dda554c2e88881216a43b4b9e401b8206006a030c92f02ae0004020801d0c3e02da00dc1f90035010600e813b00fa28c402093f5027a1b6c00389ca80830104a5f8014808328c4051807d00c2091c06180070082212422d85b70c06224444d87d302aa019c02582c71db60b540f382170b4e1b6c17887cb2c850106051807d000e02bc32e9103042e1b6c4fe8483008102be03e8061048e030c0038157047e2244057889a808314cc20a80410815028e03e8061048e030c0038157014610f411f8891113652ac057c7d300ce012c16397e3222a09f2051c007146200d40b3407d80fa028c05786da814728c403e85a501460c6406580e98b56103a067c007122d032e105800702ae00049ef8231019610e435480fb019d032e065838727be001c1958305223e055c00086210ab606dc881826116324af43d740df81f6) (q (ReplayFast.packedGroup 6 0x14da012c0070042009459b9475078e251c00b966f0e8a14dc06383f7045220f401d866b0d8602ca01dcbdb2dda22bc05940318b762ad2014c6790b7a2f6a012c0250ce219f433c88ef0761009601880212aaa14dc003952100522fb4143828905560ad41d78745056e074c87c80248053001c1268028806343742da84ad09910086010852b036500a635c8b16804b001ca17822906b62172010d55500422cdca2980c50316001c0288f5325f6342c08b8715115e0d5441e8756804306cc2ef8f68803b001c060400f93d227ac4f989e113e2279c2678bc88017001c7204009aaa239b2003c025003a002448681570002003c013800700523b3c01d802116be11fc0058fe51f920344150400b8016002486d8157001e001c767803b093a14dc32a890d007a00c47e68fa105360e54035403d801e00244868157000220c4a8885a70b6220bca7f8fab0f725e1c7e04021808a0074010803d0052002c00480630caa055c020823103a20182010c0290012002c32a90db121a055c01083950a6d0086004803b0016018c32a95a70502243410c8edb004255c400e81c71ddd0116014801d0012002c32a90db121a001c0ab82ad014a011401e82192a820e7c16d839506ae0d6425e8536808b001c033808f04620074767815700025f940074041801e055c0008027000e00749068ece807b00ec0038ecf00160024486815700023ef478e8fc11f7655c424287508077002c03180090caa436c4868007008d00c6004890d0b623f32014c00b00c6002432a90db121a001c02380090016085400e865521b6055c00081d527d2169c7768eef10623ba200ec00b00c6002432a90db121a003c0398007003a009402385850f4a075429b87130f0a34fc08e890111fe163c47e40258012002cb7981b2803b00740ab8001001e002c004890d004e00a4b79802520362b7403c90048053007401480531e0100a6005800f000e055c0008f6515ba1bf47af402582ae00040078027000e2d7c9d883110f76048c8bf9531011500760058add001e07cc0048655000e055c00081b70052007493f810501f21eb43f096cb0aa656bc76a401d82ae00040078009121a009c039800700522d7c0a380791efd002e0078073000e002c4b5813d00520c62005c009121a005412380c302ae17fc9058bcd0ad2388c10a804f01ca12cc22840098062091c00e80c3001e00940ab8001004e001c020810d00123b3c2998505009e002c11f95f70122048c098804906da5b1c7298821058e16bcb3d87bf0f6e465c86f90b50fd600f436d400b803a02240074009803a00c4007802500e600ec00484a7003a005424483fb0b4e0074012800f00e6035439b867502ae000401380f900ea1eec8bf87bf21be091c005403d873e560485496b0801300740078157004a08fc0008027007603e403a87bd24661eec8bf87bf21be01cc06a8041021a00c412380c3017e002420886ad0c8600f41ff886b27a6102c2d3820d02aa450497082f10db639541ef852710b605440918125071e0244a5480390332015a01ec01d001e055c3eb80008013055c00080bf003a003c012823f004e00ec07c80750f7a48cc44581230622052c0a48501070e002428989570c9a00f439c80490f3a206464c83248013003c01281570002009c01d80f900ea1ef491980bf047e222c091814b0a0200743df91970082043412380c300e6001c0048045010612249e994d300d249ac26185bb003215d4406408380620074012804907b501a624493d329a6169c40a4045804a07ec0074009801e03e401281570002009c03a87bd246602fc0a483870296140411f87bb22fe1edc85a87bf232e091c00e80c3006e01147118b3705fe49fc2b18009035e103406b83f5102a4efc0f39504807700940078073003a03540ab80010082043401882470186009c00384250872105411f888b024601242138037007616bc0fd967b0a02146c3df8417232e1224a6988148083091c00e80c3004a003c003815700020f2402086e91d9e033c8cf8163082e21ac2134041803a04f40ab8001001e009c0204031803a00c4029813c8093003c0ab8d43000100ee00e80071d9e055c000800f017e009403981fb12d6216a018c00708e2007656e800f003a025c04f401d804a01a42d4800700623b3c00e8add001e055c0008027010600ec242840704763f1c5af814f0c4207ec1548a2500d601247d08fcf0422195c4604083800e55c404186cb235a0ac400b8c708107003c56e85a9010601ac3a080071d9e018c2c281570002021404c823b1e8a1afc3ba857303f63e9c1088b7281332b747e481e31f9d02162d480851f923f3c31086bf0e5a30a420d8be8810b001c7678157000208ec7a286bf2e6a15cc20d8be08107001c76781570002003c01380ff041e1efc3db9197105a30440738f4480d7001c767815700023eec11d8f1c80d300c456e801d1f9a001c767800f004a055c00080270b5e08ec7f297bb012e3fb47ef823916be0122018c01d15ba003c01281570002009c123803100d235742d78d592cf61efc3dd90df22fe002a034c0690049010607c9302803b2b74020801c80630094018806982ae000496d800e8063055c00080bf15ba018c2f88585001e00940138007006207ecb3d8bd70f7e1eec7af919722fe542493f85530b1a166459b825111bd) (ReplayFast.packedGroup 6 0x1c00784230006555420f83e30ca201a401c804700821d8c01b90ab000206e44928d2100ae0184193822127c6178c10f82f30a0d011e0038651215600040e781b9124224b44929501220e1b2c36188af122a2464164868712560b2c18f83668073001c007841f07c6108c001865100d23c54023803880d31d041c981cc808f001c001841f001e108c1f190ab00b62cdc0ad86510ec600dcaaa804700ce159c03181770bc601341b283770441018e0038062808f001c0078423000601043288763006e5554690805700c20c9c11093e30077178c1b240398006001420f83e3001e555401d8038808b22d4acc403b800e000453081b701763fe4050801c8073001caaa81cf00021f24a894023a2da4d74a864017802e275200fc46b08ca2bea00bc20513a1000e003841f2aaa000c00784230cb6007c00b8035077659bc0458bc5107a08a406487570f1e1e0c01195010075008e1798038803f001c0078041083e555400184230cb60f8c1e3916d003e089c881807f00460ab417989390073001c03f8227000254043c787830a722d32011d56f1271007e003800f0082107c1f183c722da000c00f808b011a2f140d182af004655bc8b18081008d007e003800f083e0f8c00184230cb65554000804d00720ab41d08245011e007c034883d045200eca098045119501a60039111155e043c0d981a8807755dc0d34039800e0104211865b00b655bc163801f06ee01aa00fc0071afa1a8c4c04003800e003c211865b00b600dc59b8039003e010401d956f00ce01a4001804d25460b1c1a1835100d757d43cc8385011d01a62b3842d0e36026a033c00703264b940ac8bc48077001c157829725ca2f1200fc00700722cdc01b841f001e108c1f190ab00b6007c020803b010208ac031c98525462f1201dc03b00e259ba020c007070100ee163804d290206b48b186d8803f001c01c8b37006e003c20f84230cb60f8c855805b0c3e555400082b1055e45b45e2801f25ca4a8c474803b0d560b74115911106a61e64395804107f658fc5294039800e2cdc007841f0846196c1f195552e9a348488c916d00ae443c19381d305c200e403093e300c6023c115815f000e444459b800f083e108c32d861f07c6555400094690f321cac0ed84f307f601062d38041017e51c43628ee880c7001caaa8d2100ae003c1224061800e015c0078bc480af01340ce808c8073001ca53974d22da446469081af0846196c00082af05c20b6c1738bc500724f8c0f3805706fe06d405280611afa21ca030c79906b61cac07b80612302001c74b8e8d14c63a52030d181008202fc73b8e6d03b239d202bc00703521c6cbc783b101561d243518798809306e4237403b806e34d2012c55704da023a010c00706ca06fc1bb94ce801f001c010802515ba251c48191890076555400080c5008a01248809501117a1b2c45782ad0e8a08a441e800f13990126aaa8001004a00ec4818add008a031401089470081011e114883d1271011600387c92df625fc44b87bb22fe00f443080bf1dd1010647188db08c6236201dc025004200d421194532222016c01d84b5267a306c8dc82c5057e04d201dc007222200948c4910329d6514c0108e572a1a108ca9085230fa65554000915f06ca3d1421f80071e2a000401d8503037211bc88788da80773f844c5906a804b001caaa8021004a00143fa91031cae514c88887d3008212ec113899b08360004062978f0236160c06e803b035e03cc01ec00703721f2201dc0072aaa1fd4062911128a612ec29b841b1cae440c0028501000200f4690911928ae1e5c395803b017e3ba47778eed007e11e414a403baaaa1fd420d80c5007500f601e88c92df602fc58b86371dce5af4a8087ae8083001c25d841b0002529c1a480c52f1e073c2c1803d0336078201ec00700a5009600380252aaa00f425d84b1097a2cdc1df90dd0452106c0e78044807b001c01281210f36008429b864b2aaa0314000803d039e3f0c59b83e322325e3c829800700ad00f601281210f36008429b864b2aaa00f4a80878500820cf40c78045800e20f40628001008a2fc425189cc808b001c00087c92df618dc32f4041800e0484b5e95010a6e1e14aaa80c500020d6411480371f86589c1f1854d01e61f24b7d81b90c6e249a01ed555018a009401085370c9604843cd803d2f1e01041e183e30fa6075a020c3bb15e100f60038021166e51d44a38229107a02ca012c0072aaa0004012864b0a6200f459b9475078e031400b81cf0fa602340458045045220f402088eb0d72183c2c197f31d3a0fec340832d074203ac184835c807b001c0129555018a00f42da85bb0c960084000804707c61f4c2c180492232015e01d87c92df618dc3d040498a620314325800100922c5c00396bd159e014e3e480f28093001c3a58e9d060a2c5c07996bd2a021df43e496fb0c6e06e45688ae716322b245948695062d010658b80f30f0a0104b7d4047800e55542988fc3045220f40e78a691d3a2bc4b5e8ac30f0a0d8201ec3fb004a192c29880212aaa475c01e4045800e104a020c0070b8220f411485c4807b001ca8687d308560004062978f0ef2110c2c1869d00761f24b7d863717fa26942c58467180100ee01d8a43148e162c51f403b843604da012c021004a106c1e183bf002e023430383fb095a)))) (q (q (ReplayFast.packedGroup 6 0x26003803307c6251c20d8003001e15a41dc84e50002004c00e8e69007639d4004863716120194024401d800e000c0079103031213947f394a7222200cc1f187d32092251c20d85690ad60ee41de80c5003a00a430d96310486008c5d484bd235a53ac0888ef4804714dc393811b1222008cbd6879717424722011c0072fae0e9c15591c8803b1f4c35b80250f021df463c873b05da046c0c68c95058d003e003800300660ee41f184e5000200740e78053000a440c88883c52242017400b841b0046003c55782270a6e03140878349069e0d5424d80312f5a15b4337869b0f2e0bb439d832f2702012c046400f800e008c019800307721394000801d039e0f8c0298005078a017400b841b0a0252bc0628001001e246c7e582091fc5003e00381cf000200740628ee5001e18dc584846113b5008e003803300060ee42728001003a073c1f18053000a0f1402e8017003f14ac0d8401796161a6c87d8017003e008c57e405d81c6251a029c00709ca073c000801d000600cc1dc83e30026399c736805300ba106c32886471cf23d5c73b86bf16064cbc2a1405d800e014c272800100660f8c0098e6d007e39a40e7801d0006108c280805d295e39dc31680a880bb157c7368c6b18da16d469d90dd17b639cc23b83e480a7001c01984e50002004c7348e67039e007473a86370cbe1394000801307c639b43ba8e77007e000c1dc841b0c9639e47ab86bf02164cbc581403389ca00040098033006a38f2019c0070842016c20f84e50002004c00183c10d4e014c027804d009641248b68033049a07f40e78181221e463c03391031cda39d403088c300ba39c2030c8b31ced01760038e6900ca228c4a28e770dd6292a019c00700a6013c001804d20920f04353841f0842139400080610ad2019c02e91030aee529c0c48033057e338c67e8cf52fae33a417981b9060d00ce20f842100a6013c001804d209201841e086a70ad2019c02e857700d20fec03580330eb501ae2108053009e000c026904900c2107c1e086a70ad2019c02e85770ac603342df40698842014c0278003009a4124030841f07821a9c2b4806700ba4444a5385770ac6016c927811a80bb1394000801300b90186029804f0006013482483c10d4e107c21084e50002004c00e977907f612b40308e6d1ce22bcc2b98e770c8e192c0338e751cf21bac57c4061883e000c35384212ef20fec256842b000a448403081b309350186003911122060014af2405380060f04353841f08420234045978d0246014cbbc83fb08ee13a42568061000a444487b80e12f79018627280011e9a107c28080131cda0c84739405388420f040298003011a5e3404586a7083e139400080130ad20184033805d98da0172033c78709721c7a030d103222205e44d7405d800615a47a6805b09ca00040098e6d007639d457c8af30ae639dc461864b146e39c2029c007011659bc00186a700b613940008013049a015c0e7818103065d340e981850ac6440c170842d22c61a140b4836107e612847354049800e015c7f39125221e02ca01cc00700aa0314b7d89e31fce273a009cadd0026000c2a980390ad207b48ef877100921eea01cc0391de101260b58fa0807300e40094047806e57041f194451a1a06aa01cc8970f7e465c52480028027001c01c8add1f5e00fc0098fb71206191c28080468027001c024803915ba3ebc001855300a6192c78a805d00263ed202ec0070d7e000c3258f5715ba0154039818700ba018c527851900c1018e0038003083e0ee47ab85c115ba054c24484c3018a01940a14061800e293c8ab86eb14a1017620d897880a7001c2e0804900722b747d780030aa6004c7da8a8b2a923d5c78a8a4f0d7e0bdc37584328027001c0399511105e45f400983f500ca172a024c00700722b747d7803f0006187c2118501008e3edc3198f15151631e47da8a4f08f220c414a85a707a1011e0038faf19c6328400190dd0b6a34ec23b963107ca3ed201cc007004e015400185531f722b7401c8faf0ae600fcacc8835106e1e8c3da80470b4201742cf846d0c3e18842108fb7077207f457f4047800e5664417917d00e6154c00e85691f6e0194a8440458d7e212a020c0071e2500ee003819480471184582400f800e274458087c90c5a51c2001c007000600ec7e1841b001e2b7401c8037166e0104aaa8b1700ae443c58b8b37004615142ce85892b9d0106a80911900cd00ee0038041007655540e7800f15ba00e40038001018a014a020c0072aaa073c0078add0072000c20d83bf008254845ec4041800e106c0e780390f1a2f6201dc0072aaa073c0078add0072000c01d841b077e2f643c695208077001caaa8001039e003c56e8039018a03cca38862d0a5100e6b428585009a0232001c007001e5554000841f07c6000c35a824d007600e402480071a5234e468487751a6d00e6003803b083e5554001824d0d6e003c21183e32156187c00080471a5234e4a1080388077001caaa8003049a1adc35a82c3057e108c007803700821d2c32d8bc500c6088401d4041800e107caaa8003049a1ad416286bb001e108c1f190ab0002010478a8d291a7219442b98d370b525aec118808d25ca525c2a24041800e107caaa8003049a1ad4007842307c642ac00081b9124900e635d80450ae62c342318b068007) (q (ReplayFast.packedGroup 6 0xee0068630801700b408e8d3f0016000c31886db001e50d201cc2e32f6500de15782ad00cd00d6014808c806701541f4403180aa00ca012c0550049008602a8020800325c4000402f80de0002015c02f000100a60218000804f0d6442e4023a7e6000200fc17f07d50076900800a80372d1c00540178e9602a2009c1b90015003e02a8a7c8017000c0344009a1ba02da003c1db0dba12641fd400395ba000c003800b0fa641242729103011e444400280130012000405f8017013e014c062810f06aa00c4007931f0445005e00180070026440c8888005003a529c0c480970036266c0078423002e14dc3c096ff05b1006e00484e5000202fc00580072222440c00e8c79018a247c048808901461afc50740178026001c211800300161d6c1dc94a7000a158c2b58add0fa641244a3911117b600a430d82430045003e003800b00261d6c00184e52206023c888801d0002106c3258523123e024404480b48017004c0038add128e001400e800909ca000400580bf001e020c01e80490a1e18840ee8934801f1394000803f000e440c0f38005002600740018553001e005c040400f8012139400080bf00062b74a578007222203dc881808f003a143c04a8449037a581c35e843700ca09bcab685732e7d002e009800715ba251c88880f72206079c01a8005003a002427280010006154c99e810f018a02bc04b800f0016012c01e80490a1211e437985a90fb9002e2728001007e000c56e94af000e440c0f38005002600740048553001e005c28784490016284a00bc48100e5002e1048449083628aa003c007003a002a009c4e50002001c00e8add0056004c013801b2b3220d43d1807f018600240018553017e01142a18091003e14bc2b48016805706cc0018027000a2b7429593d307260f32013cadd004e001488881b3022a054a013c003003a030c003807f1a7600242728001017e009c1de8a8b005614ac06280b88057000c003801d0012139400080bf010a2b74009803f0122042c00f856b0a4e1afc7ab807905ee0264084402780121394000801d017e000ca0680911eae1afc0628a1a803b139406284e50002002405f8003003a449456e88d511c606841dc88df11ae163c2348934803b13940008009017e285200bc393036a415a003c0070012139400080270006005c2b585630ad206e4061806b001e00ac01d803f015e01648cf80a10dfa1eb403a804107fa01c48be88ef003900ae01c8016803b0fec2d38017006e14ac0fd8814802f001c2728001037206dc00e40078012139400094c9000e005c015800e8073011c0b8402b89ca5a84000400789ca000400b8003000e031405788c8802f002427280010006030400b83b9005607b401c402b818a000400391cc802f002427280c50002000c00b800712cd005e03d80c109ca0004b7d80c50056000c0648531018e51548928016819301ec06084e500025bec06280031eae25f4063c4e50006031c01083c508a60f8c4e740c7806e2bbc4a3407b8182139400096fb0056009c7a980f72486017a027c489027d00ae01583e3288a013c00484e5000202fc03d402b800600ac2b4800909ca00040138553018e3b1c79340c7804e335c3d687b90fc24ebc77f81ff2d9500ae060800909ca0004b7d802b009e0f8ca22807b89ca031400181b1209e273c0c280208057009c93f87ad0f561ee441693af20ce00ac37e908b00a23e440f6807a8183139400088970f7645fc93f8008800f001c0fe40bd800e06a205dc00703d502e60038206816f001c5e240b5800e0a32049c007012502ce00382828163001c1cc40af800e1f22055c0070aa102a60038578814b001c14940a3800e5e7204fc007155d027600391c68137001c92d4099800e3a6204bc0071e0d02460038f14811f001c7f34089800e53aa042c0071d29020e003902a8103001c81e407f800e31ca03cc0071d2101d60038f0c80e7001c81f4071800e3c3a035c007194501a6003816e80cf001c1224065800e3dda031c007074d018600383ac80b7001c1124053800e089a025c007204d0126003902c807b001c814403b800e3c22019c00703a5009600381ca8043001c0e7401f800e39ea00ec0071ded006e0038e968027001c746400f800e3c42004c4e50002004c001855300660f8c00484230c3e006c01d8e6d001e39dc9e68a76801f007400780030012108c02d84e50002004c00d8c6d00660f8c1c99057092215a473a803b0ad6192c0318605117a39e438f8e710a32008200ec03307c613940008013003600ec0048003001e15a41dc8947002e0074024401b800e00242118003001e15ac01983b907c613940009103294e3f9c00d8947002e007c0ee87310d7a1b2415782ad03524c0401e81b9000e3ed47d78fb30a06025200fc4e50c9622f4a2a401b800e000c27291031fce003ca5391110012108c02d861f0ad2158c2b5803307720f8c0008393013a3b3c00f8491036a18143258153117a201ca7583651fd6006c7f0401f800e017434280170372338a004c4e5003e002200dc01b1e450026019841b0012001c00784e50002004c01983e3000615a44a394af0ad60ee400e8049004a012c7db862d1fd1012e00380250c6e18847dc4025800e00940dc8fb51f5e11d47dc402596022c24230845f13b643ec593401d800e079c88180651ce9) (ReplayFast.packedGroup 5 0x141411b872d0a1a2e043d38bbc80030184059848f005200140058647006a00440c8800707f60024b37801f006e175c2ea80572c2200641b280011e4600ac14e8026806300a400581c30ca200960058647011602ec03e800b2f7e013c02e842902b9005e001813a8023005c01a400b8006009426b801100d204f4270800d0c5e07dc358800a804b04f4018800b00d20034008803f017e00b401288e1043e0954465402580d2003401f80bf005a0784470824f119a00dc0ce8024806304f40058305040600341cd874b002201a438e85c1093a02fc01688e511c20ca445588b100665c844b588c70692232c1248253006100ce3c8878111c6239c2cd836f0063232404d88cc8017170424e800b0042000c03486db001a0e2401980390e9600ec05f802d11ca238401e87910f02238c47386890d9a1bd445588b10b360dbc46488cd05c200c201ec00d005a02fc0b688da8077008400180690db60e2401f40398042000c03486db0712018401f4033800a0044056896b022e4dd403088f08043000c09e4017806e1b2a005c71100c2002c38886db115e135c034838b002e1afc5e1400b8846002c25790dd097a1c5c38883fb24a201842ee80210d6a1b1c15782ad05e6574405e400b897a1c4429593d300c2029400286db0bba024c00587cf14cd008601080390e22242c38b8033011a00dc01e40338e8200ec019403daaca00c60ce80308073013401493e325460b6c01840218e22242c3a08021007a029c019809102f606e402084bf015600e2020c7111e4601040e4830a80831c4479180912252491c043844f049500f6388803b800614ea010c021005200ea019c0a708460fc200dc003027a000c2d2803d0006010402280430be21d2c02480470996014439c8471001a00b42d780690c6e004c00d87ad0f66469412d825f046a0e2436d821d29c622fc4f189f302fa00cc39993790792102445c4047801a00b403484eb02da011c0be8535129e29744f44049863200340a28068808f00340098c9d098a01a471194e30db61b3c1c4806d104611c43fd81272dc10116001800d017e000c01e800d00d2138400982370c4e096c3fd87fd21aa45fc1e995ac808702fc0064041800601a4020839109ad01068819111011200fe006802d253500f6001806903de169201dc057016d009e031922d00ed0066b0886cb005e000420d80190056588402d829d004d002e06d800b000601a431886db0eb22a9201ccac108d22ada005c03d013a00e400586db0eb2003c08b88c68017002c08b80610a5a122405894188017002c04e803b0072047469f81b3001e231a01dc1b30075002e005803d8006))) (q (ReplayFast.packedGroup 2 0x1e000801a800b000c0e140018006001400b80010016191c00e84e08003008c014800b0c8e00040038651006a59bc05b802501365c8420d9611005d001e00280170016191c0034001800a005c005864700620004436800780d2003435481610a650006059800b0c8e01840008069001a1aa405283f10a76) (q (ReplayFast.packedGroup 1 0x2fc01680050232014412c88c6800b00040108003001a00b41da400180060014003800f0012017c3d687b9027601a40028001112e1692004c0130009) (ReplayFast.packedGroup 0 0x2000c550801b00020084001800d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40616 : (runProg 6 (evenMask 217) (s40616,get4 s40616 0) p40616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h71 h72 h74 h80 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s40616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7520,(R u1 Z3 1)⟩,⟨Z1108,Z4995,Z1108,Z1108⟩,⟨(R u37 Z1961 37),Z5828,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2832,Z6820,Z2832,Z2832⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3810,Z7810,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5125,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),Z6078,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2943 121),Z6951,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z680,(R (R Z4765 u8 8) u72 72),Z680,Z680⟩,⟨(R Z1498 u85 85),Z5386,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2435,(R Z6344 u80 80),Z2435,Z2435⟩,⟨Z3187,(R (R Z7210 u10 10) u74 74),Z3187,Z3187⟩⟩,⟨⟨Z922,(R (R Z4872 u8 8) u72 72),Z922,Z922⟩,⟨(R u91 Z1596 91),Z5535,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),Z6670,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3300,Z7367,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7560,(R u65 Z31 65)⟩,⟨Z1140,Z5022,Z1140,Z1140⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z5863,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u52 Z2860 52),Z6860,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3841,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1356 u74 74),Z5178,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2339,(R (R Z6186 u10 10) u74 74),Z2339,Z2339⟩,⟨(R u121 Z2977 121),Z6990,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4792 u8 8) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1514,Z5409,Z1514,Z1514⟩,⟨Z2451,Z6390,Z2451,Z2451⟩,⟨Z3206,(R (R Z7246 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4894 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1645,(R Z5670 u36 36),Z1645,Z1645⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6722,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,⟨Z3319,(R Z7402 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,Z7685,(R u1 Z103 1)⟩,⟨(R u71 Z1193 71),Z5044,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u98 Z2160 98),Z5976,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u52 Z2878 52),(R (R Z6905 u10 10) u74 74),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u44 Z585 44),Z4355,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1390 91),Z5324,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2376 u102 102),(R (R Z6224 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3091,Z7026,Z3091,Z3091⟩⟩,⟨⟨Z787,(R (R Z4809 u8 8) u72 72),Z787,Z787⟩,⟨Z1536,Z5452,Z1536,Z1536⟩,⟨(R u57 Z2490 57),Z6512,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,(R (R Z7284 u10 10) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z1021,Z4916,Z1021,Z1021⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5744,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2753,(R (R Z6761 u10 10) u74 74),Z2753,Z2753⟩,⟨Z3380,(R Z7442 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3743,Z7774,(R (R Z167 u8 8) u36 36)⟩,⟨Z1228,Z5085,Z1228,Z1228⟩,⟨(R u44 Z2227 44),Z6024,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2911 u116 116),Z6929,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z648,(R (R Z4747 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1425 91),Z5365,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,(R Z6294 u80 80),Z2406,Z2406⟩,⟨(R u121 Z3144 121),(R (R Z7186 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z883,(R (R Z4850 u8 8) u72 72),Z883,Z883⟩,⟨Z1552,Z5490,Z1552,Z1552⟩,⟨Z2574,Z6600,Z2574,Z2574⟩,⟨Z3276,Z7312,Z3276,Z3276⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4953,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5780 u36 36),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2792,(R Z6784 u80 80),Z2792,Z2792⟩,⟨Z3489,(R Z7478 u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z7536,(R u1 Z9 1)⟩,⟨Z1112,Z5005,Z1112,Z1112⟩,⟨(R Z1983 u7 7),Z5836,(R Z1983 u7 7),(R Z1983 u7 7)⟩,⟨Z2839,Z6827,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z343 71),Z3817,Z7817,(R u71 Z343 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5136,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6092,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),Z6957,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z687,(R (R Z4776 u8 8) u72 72),Z687,Z687⟩,⟨Z1502,Z5393,Z1502,Z1502⟩,⟨Z2439,Z6356,Z2439,Z2439⟩,⟨Z3194,(R (R Z7229 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨Z927,(R (R Z4879 u8 8) u72 72),Z927,Z927⟩,⟨Z1620,Z5596,Z1620,Z1620⟩,⟨(R u52 Z2648 52),Z6686,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3305,Z7372,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z7655,(R u1 Z38 1)⟩,⟨(R Z1144 u85 85),Z5028,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2093 121),Z5870,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2864 52),Z6871,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3868,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),Z5184,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2354 u38 38),(R (R Z6191 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2981 121),Z7004,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z749 u7 7),(R (R Z4796 u8 8) u72 72),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1518,Z5414,Z1518,Z1518⟩,⟨Z2455,Z6460,Z2455,Z2455⟩,⟨Z3210,(R (R Z7260 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4900 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,(R Z5715 u36 36),Z1654,Z1654⟩,⟨(R u37 Z2703 37),Z6728,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3341,(R Z7408 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,Z7702,(R u65 Z118 65)⟩,⟨Z1205,Z5052,Z1205,Z1205⟩,⟨(R u44 Z2175 44),Z5994,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2889,(R (R Z6911 u10 10) u74 74),Z2889,Z2889⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4735 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1394,Z5338,Z1394,Z1394⟩,⟨(R Z2381 u102 102),(R (R Z6228 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7034,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4821 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1540,Z5460,Z1540,Z1540⟩,⟨(R u121 Z2523 121),Z6570,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,(R (R Z7291 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z1032,Z4930,Z1032,Z1032⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R Z2774 u38 38),Z6765,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3446,(R Z7456 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3749,Z7785,(R Z189 u72 72)⟩,⟨Z1234,(R Z5092 u36 36),Z1234,Z1234⟩,⟨(R u44 Z2235 44),(R (R Z6036 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2931 121),(R Z6934 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z657,(R (R Z4752 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1429 91),Z5370,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,(R Z6308 u80 80),Z2412,Z2412⟩,⟨Z3166,(R (R (R Z7193 u10 10) u74 74) u80 80),Z3166,Z3166⟩⟩,⟨⟨Z905,(R (R Z4855 u8 8) u72 72),Z905,Z905⟩,⟨(R u27 Z1564 27),Z5494,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2586 98),Z6620,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3281,Z7318,Z3281,Z3281⟩⟩,⟨⟨(R u21 Z1096 21),Z4959,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5787 u36 36),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2802 u102 102),(R Z6790 u80 80),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3517,(R Z7486 u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7543,(R u1 Z16 1)⟩,⟨Z1132,Z5011,Z1132,Z1132⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5849,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2847,Z6838,Z2847,Z2847⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3823,Z7840,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1329,Z5145,Z1329,Z1329⟩,⟨(R u101 Z2313 101),(R (R Z6170 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),Z6976,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z706,(R (R Z4784 u8 8) u72 72),Z706,Z706⟩,⟨Z1506,Z5400,Z1506,Z1506⟩,⟨Z2443,Z6369,Z2443,Z2443⟩,⟨Z3198,(R (R Z7235 u10 10) u74 74),Z3198,Z3198⟩⟩,⟨⟨Z932,(R (R Z4884 u8 8) u72 72),Z932,Z932⟩,⟨Z1626,(R Z5615 u36 36),Z1626,Z1626⟩,⟨(R u52 Z2654 52),Z6710,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3309,Z7385,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3645,Z7662,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1148,Z5033,Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z5955,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2869,Z6876,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z557 91),Z3880,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z5315,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2359,(R (R Z6202 u10 10) u74 74),Z2359,Z2359⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7010,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4800 u8 8) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1526,Z5423,Z1526,Z1526⟩,⟨Z2475,Z6464,Z2475,Z2475⟩,⟨Z3234,(R (R Z7266 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u52 Z999 52),Z4904,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1658 u80 80),Z5728,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z6749 u10 10) u74 74) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3355,(R Z7426 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,Z7721,(R u65 Z129 65)⟩,⟨Z1212,Z5066,Z1212,Z1212⟩,⟨Z2214,Z6006,Z2214,Z2214⟩,⟨Z2899,(R (R Z6916 u10 10) u74 74),Z2899,Z2899⟩⟩,⟨⟨Z628,(R (R Z4739 u8 8) u72 72),Z628,Z628⟩,⟨(R u27 Z1398 27),Z5348,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,Z6238,Z2389,Z2389⟩,⟨(R u57 Z3112 57),(R (R Z7174 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4831 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1544,(R Z5468 u36 36),Z1544,Z1544⟩,⟨(R Z2537 u97 97),Z6580,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3267,(R Z7301 u80 80),Z3267,Z3267⟩⟩,⟨⟨(R Z1039 u116 116),Z4943,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1788 u36 36),(R Z5765 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2779 u38 38),Z6771,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3463,(R Z7462 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3754,Z7794,(R Z193 u72 72)⟩,⟨Z1242,Z5099,Z1242,Z1242⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6054,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2935 121),(R Z6940 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4757 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u21 Z1455 21),(R Z5376 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2421,(R Z6320 u80 80),Z2421,Z2421⟩,⟨Z3175,(R (R (R Z7199 u10 10) u74 74) u80 80),Z3175,Z3175⟩⟩,⟨⟨Z910,(R (R (R Z4861 u8 8) u36 36) u72 72),Z910,Z910⟩,⟨(R u27 Z1572 27),Z5499,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2597 52),Z6624,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3288,Z7337,Z3288,Z3288⟩⟩,⟨⟨(R u21 Z1100 21),Z4964,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1882 37),Z5793,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2806,Z6795,Z2806,Z2806⟩,⟨Z3524,Z7504,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,Z7554,(R u65 Z21 65)⟩,⟨Z1136,(R Z5017 u36 36),Z1136,Z1136⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5853,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2856 u103 103),Z6853,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u65 Z450 65),Z3833,Z7848,(R u65 Z450 65)⟩,⟨Z1346,(R Z5154 u36 36),Z1346,Z1346⟩,⟨(R u101 Z2322 101),(R (R (R Z6176 u10 10) u74 74) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),Z6981,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4788 u8 8) u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1510,Z5404,Z1510,Z1510⟩,⟨(R u44 Z2447 44),Z6378,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3202,(R (R Z7240 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4888 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1632,Z5655,Z1632,Z1632⟩,⟨(R u52 Z2662 52),(R Z6716 u80 80),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3313,Z7395,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7675,Z88⟩,⟨(R Z1173 u7 7),Z5040,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2118 44),Z5966,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2874,Z6883,Z2874,Z2874⟩⟩,⟨⟨Z570,Z3884,Z570,Z570⟩,⟨(R u91 Z1385 91),Z5320,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,(R (R Z6214 u10 10) u74 74),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7015,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z780,(R (R Z4805 u8 8) u72 72),Z780,Z780⟩,⟨Z1531,Z5432,Z1531,Z1531⟩,⟨(R Z2485 u80 80),Z6488,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3245,(R (R Z7271 u10 10) u74 74),Z3245,Z3245⟩⟩,⟨⟨(R u52 Z1008 52),Z4910,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z1752 98),Z5735,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2734 101),(R (R Z6755 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3373,(R Z7432 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3729,Z7732,(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),(R Z5078 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2221 u108 108),Z6018,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2906 u116 116),Z6923,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4743 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1421 91),Z5359,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2402,Z6264,Z2402,Z2402⟩,⟨(R u121 Z3137 121),(R (R Z7180 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4842 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1548,Z5478,Z1548,Z1548⟩,⟨(R u52 Z2552 52),Z6593,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3271,(R Z7306 u80 80),Z3271,Z3271⟩⟩,⟨⟨(R u21 Z1051 21),Z4947,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5774 u36 36),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2784,Z6777,Z2784,Z2784⟩,⟨Z3472,(R Z7467 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3792,Z7805,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1250 u72 72),Z5115,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2278 37),Z6066,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),(R Z6945 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z673,(R (R Z4761 u8 8) u72 72),Z673,Z673⟩,⟨Z1483,(R Z5380 u36 36),Z1483,Z1483⟩,⟨(R Z2430 u103 103),(R Z6332 u80 80),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3181,(R (R Z7204 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z916,(R (R (R Z4865 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨(R u91 Z1586 91),Z5505,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z6654,Z2632,Z2632⟩,⟨Z3294,Z7344,Z3294,Z3294⟩⟩,⟨⟨(R u21 Z1104 21),Z4984,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),Z5820,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z6801,Z2824,Z2824⟩,⟨Z3545,Z7510,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z7531,(R u1 Z5 1)⟩,⟨Z1109,Z4998,Z1109,Z1109⟩,⟨(R u37 Z1969 37),Z5829,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2833,Z6821,Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3811,Z7811,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5127,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),Z6080,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2944 121),Z6953,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z681,(R (R Z4766 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1499 u85 85),Z5387,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2436 44),(R Z6346 u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3188,(R (R Z7212 u10 10) u74 74),Z3188,Z3188⟩⟩,⟨⟨Z924,(R (R Z4873 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1597 91),Z5587,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),Z6672,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3301,Z7368,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3614,Z7640,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1141,Z5024,Z1141,Z1141⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z5864,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2861,Z6861,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z541 91),Z3854,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1357 u74 74),Z5179,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2350 u38 38),(R (R Z6188 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2978 121),Z6991,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,(R (R Z4793 u8 8) u72 72),Z724,Z724⟩,⟨Z1515,Z5410,Z1515,Z1515⟩,⟨(R u44 Z2452 44),Z6394,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3207,(R (R Z7247 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4895 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,Z5691,Z1647,Z1647⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6723,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3326,(R Z7403 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,Z7697,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1194 71),Z5047,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5982,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2879,(R (R Z6906 u10 10) u74 74),Z2879,Z2879⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4659,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1391 91),Z5325,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2377 u102 102),(R (R Z6225 u10 10) u74 74),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7028,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z789,(R (R Z4810 u8 8) u72 72),Z789,Z789⟩,⟨Z1537,Z5457,Z1537,Z1537⟩,⟨Z2511,Z6530,Z2511,Z2511⟩,⟨Z3259,(R (R Z7285 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1026,Z4917,Z1026,Z1026⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5747,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2762,(R (R Z6762 u10 10) u74 74),Z2762,Z2762⟩,⟨Z3441,(R Z7443 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z177,Z3745,Z7775,Z177⟩,⟨Z1229,Z5089,Z1229,Z1229⟩,⟨(R u44 Z2229 44),Z6026,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2915 57),Z6930,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z650,(R (R Z4748 u8 8) u72 72),Z650,Z650⟩,⟨(R u91 Z1426 91),Z5366,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2407,(R Z6304 u80 80),Z2407,Z2407⟩,⟨(R u121 Z3149 121),(R (R (R Z7188 u10 10) u74 74) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z896,(R (R Z4851 u8 8) u72 72),Z896,Z896⟩,⟨(R u27 Z1554 27),Z5491,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2577 98),Z6610,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3277,Z7314,Z3277,Z3277⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4956 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u98 Z1845 98),(R Z5781 u36 36),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2794,(R Z6785 u80 80),Z2794,Z2794⟩,⟨Z3491,(R Z7480 u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3574,Z7538,(R u1 Z10 1)⟩,⟨Z1113,Z5007,Z1113,Z1113⟩,⟨Z2011,Z5844,Z2011,Z2011⟩,⟨Z2841,Z6830,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3818,Z7834,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5138 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6094,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),Z6958,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z691,(R (R Z4777 u8 8) u72 72),Z691,Z691⟩,⟨Z1503,Z5394,Z1503,Z1503⟩,⟨(R u44 Z2440 44),Z6358,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3195,(R (R Z7230 u10 10) u74 74),Z3195,Z3195⟩⟩,⟨⟨Z929,(R (R Z4880 u8 8) u72 72),Z929,Z929⟩,⟨Z1621,Z5600,Z1621,Z1621⟩,⟨(R u52 Z2649 52),Z6688,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3306,Z7374,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7657,(R u1 Z41 1)⟩,⟨(R Z1145 u85 85),Z5029,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2096 121),Z5871,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u52 Z2865 52),Z6872,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3873,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),Z5187,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2355 u38 38),(R (R Z6198 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2982 121),Z7006,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4797 u8 8) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1519,Z5415,Z1519,Z1519⟩,⟨Z2463,Z6461,Z2463,Z2463⟩,⟨Z3211,(R (R Z7262 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4901 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1655 u80 80),Z5717,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 Z2706 37),Z6729,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3351,(R Z7409 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,Z7703,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1206,Z5053,Z1206,Z1206⟩,⟨(R u44 Z2179 44),Z5996,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2893,(R (R Z6912 u10 10) u74 74),Z2893,Z2893⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4736 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1395 27),Z5339,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R (R Z6230 u10 10) u74 74),Z2382,Z2382⟩,⟨(R (R Z3103 u108 108) u116 116),Z7035,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4822 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1541,Z5461,Z1541,Z1541⟩,⟨(R u121 Z2525 121),Z6571,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,(R (R Z7292 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1036,Z4933,Z1036,Z1036⟩,⟨Z1782,Z5751,Z1782,Z1782⟩,⟨(R Z2776 u38 38),Z6767,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3447,(R Z7458 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3750,Z7786,(R Z190 u72 72)⟩,⟨Z1236,Z5093,Z1236,Z1236⟩,⟨(R u44 Z2236 44),(R Z6042 u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2932 121),(R Z6935 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z660,(R (R Z4753 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1430 91),Z5371,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,(R Z6314 u80 80),Z2415,Z2415⟩,⟨Z3172,(R (R (R Z7194 u10 10) u74 74) u80 80),Z3172,Z3172⟩⟩,⟨⟨Z906,(R (R Z4856 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1565 27),Z5495,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2587 98),Z6621,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3282,Z7319,Z3282,Z3282⟩⟩,⟨⟨(R u21 Z1097 21),Z4960,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1878 37),Z5789,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2803 u102 102),(R Z6791 u80 80),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3519,(R Z7487 u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,Z7544,(R u1 Z17 1)⟩,⟨Z1133,(R Z5013 u36 36),Z1133,Z1133⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5850,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2850,Z6848,Z2850,Z2850⟩⟩,⟨⟨Z406,Z3824,Z7842,Z406⟩,⟨(R Z1330 u10 10),Z5146,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2316 101),(R (R (R Z6173 u10 10) u74 74) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),Z6977,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,(R (R Z4785 u8 8) u72 72),Z707,Z707⟩,⟨Z1507,Z5401,Z1507,Z1507⟩,⟨Z2444,Z6370,Z2444,Z2444⟩,⟨Z3199,(R (R Z7236 u10 10) u74 74),Z3199,Z3199⟩⟩,⟨⟨Z933,(R (R Z4885 u8 8) u72 72),Z933,Z933⟩,⟨Z1628,Z5636,Z1628,Z1628⟩,⟨(R u52 Z2656 52),Z6712,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3310,Z7386,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7664,(R u65 Z67 65)⟩,⟨(R u21 Z1149 21),Z5037,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u121 Z2109 121),Z5956,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 Z2870 52),Z6877,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3881,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z5316,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,(R (R Z6203 u10 10) u74 74),Z2361,Z2361⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7011,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4801 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1528,Z5427,Z1528,Z1528⟩,⟨(R Z2482 u108 108),Z6471,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3236,(R (R Z7267 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z1001,Z4905,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5729,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6750 u10 10) u74 74),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3357,(R Z7428 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7722,(R u65 Z130 65)⟩,⟨Z1214,Z5073,Z1214,Z1214⟩,⟨(R Z2217 u108 108),Z6008,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2900,(R Z6917 u80 80),Z2900,Z2900⟩⟩,⟨⟨Z630,(R (R Z4740 u8 8) u72 72),Z630,Z630⟩,⟨(R u27 Z1399 27),Z5350,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,Z6260,Z2392,Z2392⟩,⟨(R u57 Z3118 57),(R (R Z7176 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z830,(R (R Z4834 u8 8) u72 72),Z830,Z830⟩,⟨Z1545,Z5473,Z1545,Z1545⟩,⟨Z2541,Z6584,Z2541,Z2541⟩,⟨Z3268,(R Z7302 u80 80),Z3268,Z3268⟩⟩,⟨⟨(R Z1040 u116 116),Z4944,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1789 u36 36),(R Z5767 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2780,Z6773,Z2780,Z2780⟩,⟨Z3469,(R Z7463 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z247,Z3756,Z7795,Z247⟩,⟨Z1245,Z5100,Z1245,Z1245⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6056,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2936 121),(R Z6941 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u21 Z1461 21),(R Z5377 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2424,(R Z6326 u80 80),Z2424,Z2424⟩,⟨Z3178,(R (R (R Z7200 u10 10) u74 74) u80 80),Z3178,Z3178⟩⟩,⟨⟨Z911,(R (R (R Z4862 u8 8) u36 36) u72 72),Z911,Z911⟩,⟨(R u91 Z1580 91),Z5500,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2600 52),Z6626,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3291,Z7338,Z3291,Z3291⟩⟩,⟨⟨(R u21 Z1101 21),Z4965,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1883 37),Z5799,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2808,Z6797,Z2808,Z2808⟩,⟨Z3525,Z7506,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,Z7555,(R u65 Z22 65)⟩,⟨Z1137,(R Z5018 u36 36),Z1137,Z1137⟩,⟨Z2054,Z5854,Z2054,Z2054⟩,⟨(R Z2857 u103 103),Z6854,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z455 u74 74),Z3835,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1351,(R Z5155 u36 36),Z1351,Z1351⟩,⟨Z2325,(R (R Z6177 u10 10) u74 74),Z2325,Z2325⟩,⟨(R u121 Z2974 121),Z6983,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1511,Z5405,Z1511,Z1511⟩,⟨(R u44 Z2448 44),Z6380,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3203,(R (R Z7242 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4889 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1636,Z5656,Z1636,Z1636⟩,⟨(R u52 Z2665 52),Z6717,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3314,Z7396,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,Z7676,(R u1 Z90 1)⟩,⟨(R u71 Z1180 71),Z5041,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2129 44),(R Z5970 u80 80),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2875,(R (R Z6901 u10 10) u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u44 Z574 44),Z3888,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1387 91),Z5321,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,(R (R Z6216 u10 10) u74 74),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7022,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z781,(R (R Z4806 u8 8) u72 72),Z781,Z781⟩,⟨Z1532,Z5441,Z1532,Z1532⟩,⟨(R (R Z2486 u80 80) u108 108),Z6498,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3246,(R (R Z7280 u10 10) u74 74),Z3246,Z3246⟩⟩,⟨⟨(R u52 Z1009 52),Z4912,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u98 Z1753 98),Z5736,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 Z2738 101),(R (R Z6756 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3375,(R Z7435 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3732,Z7770,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1224 u8 8),Z5082,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2222,Z6021,Z2222,Z2222⟩,⟨(R Z2907 u116 116),Z6924,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4744 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1422 91),Z5361,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,Z6282,Z2403,Z2403⟩,⟨(R u121 Z3138 121),(R (R Z7182 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4845 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1549,Z5481,Z1549,Z1549⟩,⟨(R u52 Z2554 52),Z6594,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3272,Z7308,Z3272,Z3272⟩⟩,⟨⟨(R u21 Z1057 21),Z4948,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5775 u36 36),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2786,(R Z6779 u80 80),Z2786,Z2786⟩,⟨Z3473,(R Z7474 u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3794,Z7806,(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1251 u72 72),Z5116,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2281 37),Z6068,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2940 121),Z6947,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z674,(R (R Z4762 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1494 u85 85),Z5382,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2432 u103 103),(R Z6338 u80 80),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3182,(R (R Z7206 u10 10) u74 74),Z3182,Z3182⟩⟩,⟨⟨Z918,(R (R (R Z4867 u8 8) u36 36) u72 72),Z918,Z918⟩,⟨(R u91 Z1590 91),Z5506,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2636,Z6655,Z2636,Z2636⟩,⟨Z3295,Z7351,Z3295,Z3295⟩⟩,⟨⟨(R u21 Z1105 21),Z4986,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z5822,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2827,Z6803,Z2827,Z2827⟩,⟨Z3546,Z7513,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,Z7533,(R u1 Z6 1)⟩,⟨Z1110,Z5001,Z1110,Z1110⟩,⟨(R u37 Z1970 37),Z5832,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2834,Z6823,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3814,Z7815,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5128 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),Z6084,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),Z6954,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z685,(R (R Z4767 u8 8) u72 72),Z685,Z685⟩,⟨Z1500,Z5390,Z1500,Z1500⟩,⟨Z2437,(R Z6348 u80 80),Z2437,Z2437⟩,⟨Z3192,(R (R Z7213 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨Z925,(R (R Z4876 u8 8) u72 72),Z925,Z925⟩,⟨(R u91 Z1598 91),(R Z5588 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),Z6680,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3302,Z7369,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7652,Z35⟩,⟨(R Z1142 u85 85),Z5025,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u57 Z2067 57),Z5865,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2862,Z6862,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1358 u74 74),Z5180,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2351 u38 38),(R (R Z6189 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2979 121),Z7001,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z725,(R (R Z4794 u8 8) u72 72),Z725,Z725⟩,⟨Z1516,Z5411,Z1516,Z1516⟩,⟨(R u44 Z2453 44),Z6398,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3208,(R (R Z7257 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4898 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z5698,Z1650,Z1650⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6725,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3328,(R Z7405 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,Z7699,(R u65 Z116 65)⟩,⟨(R Z1196 u85 85),Z5048,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,Z5986,Z2170,Z2170⟩,⟨Z2887,(R (R Z6908 u10 10) u74 74),Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4671,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1392 91),Z5326,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2379 u102 102),(R (R Z6226 u10 10) u74 74),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3100 u116 116),Z7029,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z793,(R (R Z4811 u8 8) u72 72),Z793,Z793⟩,⟨Z1538,Z5458,Z1538,Z1538⟩,⟨(R u121 Z2516 121),Z6532,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,(R (R Z7286 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z1027,Z4918,Z1027,Z1027⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5748,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2764,(R (R Z6763 u10 10) u74 74),Z2764,Z2764⟩,⟨Z3443,(R Z7453 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z187,Z3746,Z7782,Z187⟩,⟨Z1231,Z5090,Z1231,Z1231⟩,⟨(R u44 Z2230 44),Z6028,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2929 57),Z6931,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z654,(R (R Z4749 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1427 91),Z5367,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,(R Z6305 u80 80),Z2409,Z2409⟩,⟨(R u121 Z3150 121),(R (R (R Z7190 u10 10) u74 74) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z898,(R (R Z4852 u8 8) u72 72),Z898,Z898⟩,⟨(R u27 Z1558 27),Z5492,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2584 98),Z6612,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3279,Z7315,Z3279,Z3279⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4957,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u98 Z1848 98),(R Z5783 u36 36),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2797,(R Z6787 u80 80),Z2797,Z2797⟩,⟨Z3495,(R Z7481 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,Z7540,(R u1 Z11 1)⟩,⟨Z1114,Z5008,Z1114,Z1114⟩,⟨Z2019,Z5845,Z2019,Z2019⟩,⟨Z2843,Z6833,Z2843,Z2843⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3820,Z7835,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5141,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6096,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),Z6973,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4780 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1504,Z5398,Z1504,Z1504⟩,⟨(R u44 Z2441 44),Z6366,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3196,(R (R Z7232 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨Z930,(R (R Z4882 u8 8) u72 72),Z930,Z930⟩,⟨Z1622,Z5601,Z1622,Z1622⟩,⟨(R u52 Z2651 52),Z6702,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3307,Z7375,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7658,(R u65 Z62 65)⟩,⟨(R Z1146 u85 85),Z5031,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2100 121),Z5953,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u52 Z2866 52),Z6873,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3875,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z5261,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,(R (R Z6200 u10 10) u74 74),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7007,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4798 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1520,Z5416,Z1520,Z1520⟩,⟨Z2464,Z6462,Z2464,Z2464⟩,⟨Z3219,(R (R Z7263 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z985,(R (R Z4902 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1656 u80 80),Z5721,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u37 Z2708 37),Z6730,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3352,(R Z7410 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,Z7704,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1208,Z5056,Z1208,Z1208⟩,⟨Z2207,Z5998,Z2207,Z2207⟩,⟨Z2894,(R (R Z6914 u10 10) u74 74),Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z4737 u8 8) u72 72),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1396 27),Z5340,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2385,(R (R Z6232 u10 10) u74 74),Z2385,Z2385⟩,⟨(R u57 Z3106 57),Z7036,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4826 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,Z5462,Z1542,Z1542⟩,⟨(R u121 Z2529 121),Z6572,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R Z7298 u80 80),Z3265,Z3265⟩⟩,⟨⟨(R Z1037 u116 116),Z4937,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1786 u36 36),(R Z5761 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2777 u38 38),Z6768,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3449,(R Z7459 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z191,Z3752,Z7788,Z191⟩,⟨Z1238,Z5094,Z1238,Z1238⟩,⟨(R u44 Z2239 44),(R Z6044 u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2933 121),(R Z6937 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4755 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1446,Z5372,Z1446,Z1446⟩,⟨Z2418,(R Z6316 u80 80),Z2418,Z2418⟩,⟨Z3173,(R (R (R Z7196 u10 10) u74 74) u80 80),Z3173,Z3173⟩⟩,⟨⟨Z908,(R (R Z4857 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1566 27),Z5496,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2589 u116 116),Z6622,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3283,Z7334,Z3283,Z3283⟩⟩,⟨⟨(R u21 Z1098 21),Z4962,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1879 37),Z5790,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2804 u102 102),(R Z6792 u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3521,(R Z7488 u80 80),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,Z7545,(R (R u1 Z18 1) u5 5)⟩,⟨Z1134,(R Z5014 u36 36),Z1134,Z1134⟩,⟨(R (R Z2035 u8 8) u38 38),Z5851,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2853 u103 103),Z6850,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u65 Z443 65),Z3825,Z7846,(R u65 Z443 65)⟩,⟨(R Z1331 u10 10),(R Z5152 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2317 101),(R (R (R Z6174 u10 10) u74 74) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),Z6979,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z717,(R (R Z4786 u8 8) u72 72),Z717,Z717⟩,⟨Z1508,Z5402,Z1508,Z1508⟩,⟨Z2445,Z6371,Z2445,Z2445⟩,⟨Z3200,(R (R Z7237 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨Z934,(R (R Z4886 u8 8) u72 72),Z934,Z934⟩,⟨Z1629,Z5643,Z1629,Z1629⟩,⟨(R u52 Z2658 52),(R (R Z6714 u10 10) u74 74),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3311,Z7387,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3649,Z7665,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 Z1150 21),Z5038,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2112 u97 97),(R (R Z5962 u10 10) u74 74),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u52 Z2871 52),Z6881,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z560,Z3882,Z560,Z560⟩,⟨(R u91 Z1383 91),(R Z5317 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,(R (R Z6204 u10 10) u74 74),Z2362,Z2362⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7013,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4802 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1529,Z5428,Z1529,Z1529⟩,⟨(R (R Z2483 u80 80) u108 108),Z6482,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3239,(R (R Z7269 u10 10) u74 74),Z3239,Z3239⟩⟩,⟨⟨(R u52 Z1002 52),Z4906,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5730,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z6752 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3359,(R Z7429 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z7730,Z141⟩,⟨Z1216,Z5074,Z1216,Z1216⟩,⟨(R Z2219 u108 108),Z6010,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2901,Z6920,Z2901,Z2901⟩⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1400 27),Z5352,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2398,Z6262,Z2398,Z2398⟩,⟨(R u121 Z3132 121),(R (R Z7177 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4836 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1546,Z5474,Z1546,Z1546⟩,⟨(R u52 Z2542 52),Z6590,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3269,(R Z7304 u80 80),Z3269,Z3269⟩⟩,⟨⟨(R Z1041 u116 116),Z4945,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1799,(R Z5770 u36 36),Z1799,Z1799⟩,⟨Z2781,Z6774,Z2781,Z2781⟩,⟨Z3470,(R Z7465 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3763,Z7796,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1248 u72 72),Z5104,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6058,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2937 121),(R Z6943 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4759 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u21 Z1467 21),(R Z5378 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2427,(R Z6328 u80 80),Z2427,Z2427⟩,⟨Z3179,(R (R (R Z7201 u10 10) u74 74) u80 80),Z3179,Z3179⟩⟩,⟨⟨Z913,(R (R (R Z4863 u8 8) u36 36) u72 72),Z913,Z913⟩,⟨(R u91 Z1584 91),Z5502,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2604 52),Z6628,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3292,Z7340,Z3292,Z3292⟩⟩,⟨⟨(R u21 Z1102 21),Z4970,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1885 37),Z5804,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2811,Z6798,Z2811,Z2811⟩,⟨Z3539,Z7507,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,Z7558,(R u65 Z25 65)⟩,⟨Z1138,(R Z5020 u36 36),Z1138,Z1138⟩,⟨(R (R Z2058 u102 102) u103 103),Z5857,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R Z2858 u103 103),Z6855,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,⟨(R Z1354 u74 74),Z5173,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2329,(R (R Z6178 u10 10) u74 74),Z2329,Z2329⟩,⟨(R u121 Z2975 121),Z6986,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4790 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1512,Z5407,Z1512,Z1512⟩,⟨Z2449,Z6382,Z2449,Z2449⟩,⟨Z3204,(R (R Z7243 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4890 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,Z5659,Z1641,Z1641⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6719,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3315,(R Z7399 u80 80),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7679,(R u1 Z91 1)⟩,⟨(R u71 Z1182 71),Z5042,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z2142 u10 10) u34 34),Z5974,(R (R Z2142 u10 10) u34 34),(R (R Z2142 u10 10) u34 34)⟩,⟨(R u52 Z2876 52),(R (R (R Z6902 u10 10) u74 74) u80 80),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z582,(R (R Z4023 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1388 91),Z5322,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,(R (R Z6222 u10 10) u74 74),Z2371,Z2371⟩,⟨Z3052,Z7024,Z3052,Z3052⟩⟩,⟨⟨Z783,(R (R Z4807 u8 8) u72 72),Z783,Z783⟩,⟨Z1534,Z5443,Z1534,Z1534⟩,⟨(R (R Z2487 u80 80) u108 108),Z6500,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3251,(R (R Z7281 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨Z1016,Z4913,Z1016,Z1016⟩,⟨(R u98 Z1754 98),Z5737,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u101 Z2740 101),(R (R Z6758 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3376,(R Z7438 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3739,Z7771,(R Z165 u36 36)⟩,⟨(R Z1225 u8 8),Z5083,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2224 44),Z6022,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2908 u116 116),Z6926,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z645,(R (R Z4745 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1423 91),Z5362,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z6286,Z2404,Z2404⟩,⟨(R u121 Z3142 121),(R (R Z7183 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4847 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1550,Z5485,Z1550,Z1550⟩,⟨(R u52 Z2556 52),Z6595,(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3273,Z7309,Z3273,Z3273⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4949,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5776 u36 36),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2788,(R Z6781 u80 80),Z2788,Z2788⟩,⟨Z3475,(R Z7476 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z290,Z3795,Z7807,Z290⟩,⟨(R Z1252 u72 72),(R Z5117 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2284 37),Z6070,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2941 121),Z6948,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z675,(R (R Z4763 u8 8) u72 72),Z675,Z675⟩,⟨(R Z1495 u85 85),Z5383,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2433 u103 103),(R Z6340 u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3184,(R (R Z7207 u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z920,(R (R Z4868 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1591 91),Z5507,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,Z6666,Z2639,Z2639⟩,⟨Z3296,Z7362,Z3296,Z3296⟩⟩,⟨⟨Z1106,Z4987,Z1106,Z1106⟩,⟨(R u37 Z1959 37),Z5824,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2829,Z6804,Z2829,Z2829⟩,⟨Z3547,Z7516,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7534,(R u1 Z7 1)⟩,⟨Z1111,Z5004,Z1111,Z1111⟩,⟨(R u37 Z1972 37),Z5834,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2836,Z6826,Z2836,Z2836⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3816,Z7816,(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5131,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2299,Z6090,Z2299,Z2299⟩,⟨Z2946,Z6956,Z2946,Z2946⟩⟩,⟨⟨Z686,(R (R Z4773 u8 8) u72 72),Z686,Z686⟩,⟨Z1501,Z5392,Z1501,Z1501⟩,⟨Z2438,Z6354,Z2438,Z2438⟩,⟨Z3193,(R (R Z7227 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨Z926,(R (R Z4878 u8 8) u72 72),Z926,Z926⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨Z2646,Z6682,Z2646,Z2646⟩,⟨Z3304,Z7371,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7654,(R u1 Z36 1)⟩,⟨(R Z1143 u85 85),Z5026,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2086,Z5869,Z2086,Z2086⟩,⟨Z2863,Z6869,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z546 91),Z3866,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1363 27),Z5183,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2353 u38 38),(R (R Z6190 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2980 121),Z7003,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z728,(R (R Z4795 u8 8) u72 72),Z728,Z728⟩,⟨Z1517,Z5412,Z1517,Z1517⟩,⟨(R u44 Z2454 44),Z6450,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3209,(R (R Z7259 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4899 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1653 u80 80),Z5699,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2700,Z6726,Z2700,Z2700⟩,⟨Z3339,(R Z7406 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,Z7700,(R u65 Z117 65)⟩,⟨Z1201,Z5051,Z1201,Z1201⟩,⟨(R u44 Z2172 44),Z5988,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2888,(R (R Z6909 u10 10) u74 74),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z4733 u8 8) u72 72),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1393 91),Z5337,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2380 u102 102),(R (R Z6227 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3101 u108 108),Z7030,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z796,(R (R Z4812 u8 8) u72 72),Z796,Z796⟩,⟨Z1539,Z5459,Z1539,Z1539⟩,⟨(R u121 Z2519 121),Z6569,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3262,(R (R Z7290 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨Z1029,Z4919,Z1029,Z1029⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5749,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2766,(R Z6764 u80 80),Z2766,Z2766⟩,⟨Z3445,(R Z7455 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3747,Z7784,(R Z188 u72 72)⟩,⟨Z1232,Z5091,Z1232,Z1232⟩,⟨(R u44 Z2233 44),(R (R Z6034 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2930 121),(R Z6932 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z656,(R (R Z4750 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1428 91),Z5369,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,(R Z6307 u80 80),Z2411,Z2411⟩,⟨Z3158,(R (R (R Z7191 u10 10) u74 74) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z904,(R (R Z4854 u8 8) u72 72),Z904,Z904⟩,⟨(R u27 Z1560 27),Z5493,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,Z6618,Z2585,Z2585⟩,⟨Z3280,Z7317,Z3280,Z3280⟩⟩,⟨⟨Z1095,Z4958,Z1095,Z1095⟩,⟨(R u98 Z1857 98),(R Z5786 u36 36),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2800 u102 102),(R Z6788 u80 80),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3496,(R Z7482 u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,Z7541,(R u1 Z15 1)⟩,⟨Z1115,Z5009,Z1115,Z1115⟩,⟨(R (R Z2032 u36 36) u38 38),Z5847,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2845,Z6837,Z2845,Z2845⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3821,Z7836,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1307,Z5144,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6098,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),Z6974,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,(R (R Z4783 u8 8) u72 72),Z705,Z705⟩,⟨Z1505,Z5399,Z1505,Z1505⟩,⟨(R u44 Z2442 44),Z6368,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3197,(R (R Z7233 u10 10) u74 74),Z3197,Z3197⟩⟩,⟨⟨Z931,(R (R Z4883 u8 8) u72 72),Z931,Z931⟩,⟨Z1625,Z5606,Z1625,Z1625⟩,⟨(R u52 Z2652 52),Z6706,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3308,Z7376,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,Z7661,(R u65 Z64 65)⟩,⟨Z1147,Z5032,Z1147,Z1147⟩,⟨(R u121 Z2102 121),Z5954,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2868,Z6875,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z555 91),Z3879,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z5313,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,(R (R Z6201 u10 10) u74 74),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7008,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4799 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1524,Z5417,Z1524,Z1524⟩,⟨Z2469,Z6463,Z2469,Z2469⟩,⟨Z3233,(R (R Z7264 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z989,(R (R Z4903 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1657 u80 80),Z5727,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6748 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3353,(R Z7425 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,Z7720,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,Z5062,Z1210,Z1210⟩,⟨Z2209,Z6000,Z2209,Z2209⟩,⟨Z2895,(R (R Z6915 u10 10) u74 74),Z2895,Z2895⟩⟩,⟨⟨Z618,(R (R Z4738 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1397 27),Z5341,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,(R Z6234 u80 80),Z2388,Z2388⟩,⟨(R u57 Z3111 57),(R (R (R Z7173 u10 10) u74 74) u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4827 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1543,Z5463,Z1543,Z1543⟩,⟨(R u121 Z2532 121),Z6578,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3266,(R Z7299 u80 80),Z3266,Z3266⟩⟩,⟨⟨(R Z1038 u116 116),(R Z4942 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1787 u36 36),(R Z5763 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u38 38),Z6770,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3451,(R Z7460 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3753,Z7790,(R Z192 u72 72)⟩,⟨Z1240,Z5098,Z1240,Z1240⟩,⟨(R u44 Z2242 44),Z6046,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2934 121),(R Z6938 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4756 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1447,(R Z5375 u36 36),Z1447,Z1447⟩,⟨Z2420,(R Z6318 u80 80),Z2420,Z2420⟩,⟨Z3174,(R (R (R Z7197 u10 10) u74 74) u80 80),Z3174,Z3174⟩⟩,⟨⟨Z909,(R (R Z4858 u8 8) u72 72),Z909,Z909⟩,⟨(R u27 Z1571 27),Z5498,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z6623,Z2594,Z2594⟩,⟨Z3284,Z7335,Z3284,Z3284⟩⟩,⟨⟨(R u21 Z1099 21),Z4963,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1880 37),Z5792,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2805 u102 102),Z6794,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3522,Z7503,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z7552,(R u65 Z19 65)⟩,⟨Z1135,(R Z5016 u36 36),Z1135,Z1135⟩,⟨(R (R Z2036 u8 8) u36 36),Z5852,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R Z2855 u103 103),Z6851,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,Z7847,(R u65 Z447 65)⟩,⟨Z1344,(R Z5153 u36 36),Z1344,Z1344⟩,⟨(R u101 Z2320 101),(R (R (R Z6175 u10 10) u74 74) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2956 57),Z6980,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4787 u8 8) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1509,Z5403,Z1509,Z1509⟩,⟨(R u44 Z2446 44),Z6372,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3201,(R (R Z7239 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z935,(R (R Z4887 u8 8) u72 72),Z935,Z935⟩,⟨Z1630,Z5649,Z1630,Z1630⟩,⟨(R u52 Z2660 52),Z6715,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3312,Z7389,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3651,Z7673,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 Z1152 21),Z5039,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2117,(R (R Z5964 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u52 Z2872 52),Z6882,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,⟨(R u91 Z1384 91),Z5318,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2365,(R (R Z6210 u10 10) u74 74),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7014,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z778,(R (R (R Z4803 u8 8) u36 36) u72 72),Z778,Z778⟩,⟨Z1530,Z5431,Z1530,Z1530⟩,⟨(R (R Z2484 u80 80) u108 108),Z6484,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3240,(R (R Z7270 u10 10) u74 74),Z3240,Z3240⟩⟩,⟨⟨(R u52 Z1005 52),Z4909,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5734,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z6753 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3372,(R Z7431 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3727,Z7731,(R Z162 u8 8)⟩,⟨Z1219,Z5077,Z1219,Z1219⟩,⟨(R Z2220 u108 108),Z6012,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2905,Z6921,Z2905,Z2905⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4742 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1401 27),(R Z5353 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,Z6263,Z2401,Z2401⟩,⟨(R u121 Z3136 121),(R (R Z7179 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4838 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1547,Z5477,Z1547,Z1547⟩,⟨(R u52 Z2545 52),Z6592,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3270,(R Z7305 u80 80),Z3270,Z3270⟩⟩,⟨⟨(R u21 Z1044 21),Z4946,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1811,(R Z5771 u36 36),Z1811,Z1811⟩,⟨Z2783,Z6776,Z2783,Z2783⟩,⟨Z3471,(R Z7466 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3767,Z7803,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1249,Z5111,Z1249,Z1249⟩,⟨Z2276,Z6060,Z2276,Z2276⟩,⟨(R u121 Z2938 121),(R Z6944 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,(R (R Z4760 u8 8) u72 72),Z671,Z671⟩,⟨Z1470,(R Z5379 u36 36),Z1470,Z1470⟩,⟨(R Z2429 u103 103),(R Z6330 u80 80),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3180,(R (R Z7203 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z914,(R (R (R Z4864 u8 8) u36 36) u72 72),Z914,Z914⟩,⟨(R u91 Z1585 91),Z5503,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2620,Z6653,Z2620,Z2620⟩,⟨Z3293,Z7341,Z3293,Z3293⟩⟩,⟨⟨(R u21 Z1103 21),Z4980,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5818,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2815,Z6800,Z2815,Z2815⟩,⟨Z3540,Z7509,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3603,Z7559,(R u65 Z26 65)⟩,⟨Z1139,Z5021,Z1139,Z1139⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5859,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2859,Z6857,Z2859,Z2859⟩⟩,⟨⟨(R u27 Z518 27),Z3840,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,Z5174,Z1355,Z1355⟩,⟨Z2335,(R (R Z6180 u10 10) u74 74),Z2335,Z2335⟩,⟨(R u121 Z2976 121),Z6989,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4791 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1513,Z5408,Z1513,Z1513⟩,⟨Z2450,Z6384,Z2450,Z2450⟩,⟨Z3205,(R (R Z7245 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4891 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,Z5661,Z1643,Z1643⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6720,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3316,(R Z7400 u80 80),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,Z7680,(R u1 Z92 1)⟩,⟨(R u71 Z1184 71),Z5043,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u98 Z2148 98),Z5975,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u52 Z2877 52),(R (R Z6903 u10 10) u74 74),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u44 Z583 44),Z4063,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1389 91),Z5323,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,(R (R Z6223 u10 10) u74 74),Z2374,Z2374⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7025,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z784,(R (R Z4808 u8 8) u72 72),Z784,Z784⟩,⟨Z1535,Z5450,Z1535,Z1535⟩,⟨Z2488,Z6510,Z2488,Z2488⟩,⟨Z3257,(R (R Z7282 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨Z1018,Z4914,Z1018,Z1018⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5743,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2748 u85 85),(R (R Z6759 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3378,(R Z7441 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3742,Z7773,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1227 u8 8),Z5084,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2226 44),Z6023,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2910 u116 116),Z6927,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z647,(R (R Z4746 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1424 91),Z5364,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2405,Z6288,Z2405,Z2405⟩,⟨(R u121 Z3143 121),(R (R Z7185 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1551,Z5489,Z1551,Z1551⟩,⟨(R u98 Z2573 98),Z6598,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3274,Z7311,Z3274,Z3274⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4952,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1815 u97 97),(R Z5779 u36 36),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2790,(R Z6782 u80 80),Z2790,Z2790⟩,⟨Z3488,(R Z7477 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3799,Z7809,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1253 u72 72),Z5123,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2285 37),Z6072,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2942 121),Z6950,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z679,(R (R Z4764 u8 8) u72 72),Z679,Z679⟩,⟨Z1496,Z5385,Z1496,Z1496⟩,⟨(R Z2434 u103 103),(R Z6342 u80 80),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3186,(R (R Z7209 u10 10) u74 74),Z3186,Z3186⟩⟩,⟨⟨Z921,(R (R Z4869 u8 8) u72 72),Z921,Z921⟩,⟨(R u91 Z1592 91),Z5508,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),Z6668,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3299,Z7364,Z3299,Z3299⟩⟩,⟨⟨Z1107,Z4990,Z1107,Z1107⟩,⟨(R u37 Z1960 37),Z5825,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2830,Z6805,Z2830,Z2830⟩,⟨Z3550,Z7519,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40616 ok40616)
