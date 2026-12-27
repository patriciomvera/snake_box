import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026904287588679704) (lf 57349) (lf 57349)) (node (lf 3825541129) (lf 1135039062526099552) (lf 3825541129) (lf 3825541129)) (node (lf 14027448519) (lf 6493947545257412608012) (lf 14027448519) (lf 14027448519)) (lf 16980549813)) (node (node (lf 114910844690577) (lf 1117019161089736806) (lf 114910844690577) (lf 114910844690577)) (node (lf 1369121227842879528) (lf 936847138179645452) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6241869907) (lf 108862388830222) (lf 6241869907) (lf 6241869907)) (lf 2089087)) (node (node (lf 6241361947) (lf 6346436651858344083484) (lf 6241361947) (lf 6241361947)) (node (lf 16711688377) (lf 1153019921904435236) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 8707709964190497603610) (lf 70925010329681) (lf 70925010329681)) (lf 3178773)) (node (node (lf 123705863954589) (lf 6862999537914772619308) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575599) (lf 846761396367736840) (lf 12953575599) (lf 12953575599)) (node (lf 15906726115) (lf 8707854084876131860516) (lf 15906726115) (lf 15906726115)) (lf 3293533))) (node (node (node (lf 1335431) (lf 131951865495580) (lf 1335431) (lf 1335431)) (node (lf 128655344124066) (lf 16576004104) (lf 128655344124066) (lf 128655344124066)) (node (lf 132505178595473) (lf 6493992581253686394892) (lf 132505178595473) (lf 132505178595473)) (lf 140754200477940)) (node (node (lf 5704491033) (lf 6641539518842936737816) (lf 5704491033) (lf 5704491033)) (node (lf 132504104607889) (lf 98418102239246) (lf 132504104607889) (lf 132504104607889)) (node (lf 1810525) (lf 999895880608120846) (lf 1810525) (lf 1810525)) (lf 70927023611969)) (node (node (lf 121506840682651) (lf 1035937875927810076) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026805) (lf 990895284127760444) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490641) (lf 9445471644047699640352) (lf 141302345490641) (lf 141302345490641)) (lf 3195173)) (node (node (lf 8265006124671624773776) (lf 9372062976718496792620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241696) (lf 792723697592205320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091565) (lf 8191291214212866113584) (lf 139104396091565) (lf 139104396091565)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 1116985076229275688) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 135802302988296) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 8117414146134136815628) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 6862999526919656341528) (lf 1253401) (lf 1253401)) (node (lf 4094074917) (lf 140749501890574) (lf 4094074917) (lf 4094074917)) (node (lf 1135030266232520916) (lf 1062963868517138446) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141303956250849)) (node (node (lf 34636831121435) (lf 8264916056523206393896) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810909) (lf 1062963873282097232) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 999907979665588256) (lf 15504007331) (lf 15504007331)) (lf 3522871)) (node (node (lf 88255274414894044026257412) (lf 1135039059975962682) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369674953) (lf 936852081955274760) (lf 15369674953) (lf 15369674953)) (node (lf 132507057660081) (lf 9445669817824467091516) (lf 132507057660081) (lf 132507057660081)) (lf 3416479))) (node (node (node (lf 1206980094170578948) (lf 1008911879311720512) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8707709976289488437388) (lf 76969236611084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510272597) (lf 8707863078881247084556) (lf 6510272597) (lf 6510272597)) (lf 141304224719085)) (node (node (lf 85232590957988797898440714) (lf 1080980469002698776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 1112479278651703328) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 6493992588950267789338) (lf 123710025162911) (lf 123710025162911)) (lf 3227913)) (node (node (lf 999903581552459926) (lf 1035937876733116456) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 1062926485121237000) (lf 139100905971885) (lf 139100905971885)) (node (lf 843815) (lf 8707655926492527198244) (lf 843815) (lf 843815)) (lf 3342667)) (node (node (lf 88859811084653856798556166) (lf 131956697792612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 876623) (lf 1153042459476590600) (lf 876623) (lf 876623)) (node (lf 2056403) (lf 9445732879214366670928) (lf 2056403) (lf 2056403)) (lf 131956428505099)))) (node (node (node (node (lf 90119) (lf 1134990678645768216) (lf 90119) (lf 90119)) (node (lf 96768366002340) (lf 9372081019704308629600) (lf 96768366002340) (lf 96768366002340)) (node (lf 1712209) (lf 8117261023746805940236) (lf 1712209) (lf 1712209)) (lf 991351)) (node (node (lf 936845490254913676) (lf 139654084034686) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 97318524493969) (lf 1112510063635562508) (lf 97318524493969) (lf 97318524493969)) (node (lf 6107586587) (lf 1062937480237678606) (lf 6107586587) (lf 6107586587)) (lf 141304358756543)) (node (node (lf 2214830093) (lf 6641602571436743295004) (lf 2214830093) (lf 2214830093)) (node (lf 1531963) (lf 135802975027248) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 1062958374046236698) (lf 8657838173) (lf 8657838173)) (lf 3326229)) (node (node (lf 88521223381137) (lf 9297969755648862617644) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325087) (lf 999883785980035080) (lf 12819325087) (lf 12819325087)) (node (lf 2056427) (lf 891816092124020784) (lf 2056427) (lf 2056427)) (lf 3277151))) (node (node (node (lf 872488965) (lf 131951999713310) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 135800021008392) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353681) (lf 8191093036038052151308) (lf 132506252353681) (lf 132506252353681)) (lf 8523849851)) (node (node (lf 10182981059645284696068) (lf 9297870665461944008728) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 8855301943827497320592) (lf 13289021454) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12839492374438441861148) (lf 936852081955274766) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926620958785)) (node (node (lf 103914654638221) (lf 1080987066340999196) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504365) (lf 1062952878165819452) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890896033) (lf 8117360113933724549152) (lf 123709890896033) (lf 123709890896033)) (lf 3326245)) (node (node (lf 1351843) (lf 9372062977818008420398) (lf 1351843) (lf 1351843)) (node (lf 106115557105825) (lf 990882084149297160) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135039063399415980) (lf 8707854091473201627184) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260783))) (node (node (node (lf 13356032135) (lf 1135001673762045996) (lf 13356032135) (lf 13356032135)) (node (lf 15906349229) (lf 114354578415624) (lf 15906349229) (lf 15906349229)) (node (lf 16443482325) (lf 936857583540109324) (lf 16443482325) (lf 16443482325)) (lf 70926889492573)) (node (node (lf 204809) (lf 9297969744653746339864) (lf 204809) (lf 204809)) (node (lf 9002857885867424759972) (lf 1112479278249050138) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232471708) (lf 1153042459476590606) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9482770506747171700928)) (node (node (lf 52229017165839) (lf 900815594260381736) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714816837451367415836) (lf 1062971569863491678) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852630117) (lf 8707800039481580060704) (lf 7852630117) (lf 7852630117)) (lf 3195197)) (node (node (lf 99517413531813) (lf 9371954901322555981888) (lf 99517413531813) (lf 99517413531813)) (node (lf 15302557896) (lf 1153024867290284040) (lf 15302557896) (lf 15302557896)) (node (lf 132506990543024) (lf 8707863105269526151228) (lf 132506990543024) (lf 132506990543024)) (lf 3178881))) (node (node (node (lf 95118293082253) (lf 1144019868133081152) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719375) (lf 806229005090111500) (lf 3288719375) (lf 3288719375)) (node (lf 6510272537) (lf 738675003700232206) (lf 6510272537) (lf 6510272537)) (lf 141304224653501)) (node (node (lf 837756402579759250) (lf 8486511163792654336024) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1368215) (lf 936836688792412192) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194654) (lf 8117306067439661121562) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178765)) (node (node (lf 53328528793629) (lf 1080980470076440616) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 90162369511432) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108012517094375590) (lf 8117414159328276348964) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260753)) (node (node (lf 15503532199) (lf 1117019164847833190) (lf 15503532199) (lf 15503532199)) (node (lf 12175328519692063621130) (lf 693631310173945868) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1728691) (lf 9445795936206219739228) (lf 1728691) (lf 1728691)) (lf 702645114417414168)))) (node (node (node (node (lf 286739) (lf 774704907478728732) (lf 286739) (lf 286739)) (node (lf 12550791341) (lf 1135043461646352504) (lf 12550791341) (lf 12550791341)) (node (lf 184724396580942) (lf 6493974566855176880140) (lf 184724396580942) (lf 184724396580942)) (lf 2040055)) (node (node (lf 188435) (lf 5829873772398985314328) (lf 188435) (lf 188435)) (node (lf 132503030849681) (lf 1153057303689166860) (lf 132503030849681) (lf 132503030849681)) (node (lf 16846135515) (lf 936838887815544846) (lf 16846135515) (lf 16846135515)) (lf 1153061708849987774)) (node (node (lf 51129505521677) (lf 9297933718055750565916) (lf 51129505521677) (lf 51129505521677)) (node (lf 105016045559963) (lf 1112511165563125808) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010313249) (lf 9445669799132769419290) (lf 70925010313249) (lf 70925010313249)) (lf 3277083)) (node (node (lf 123708011454621) (lf 9298023798844391161900) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 792721498568917000) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399517228) (lf 8707709976285125509168) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3211625))) (node (node (node (lf 2483134469) (lf 810740301567524904) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 98417296834568) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069898670224) (lf 891809492638236684) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16980599019)) (node (node (lf 10671562903) (lf 6641602569237720039448) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 120952453488654) (lf 483379) (lf 483379)) (node (lf 139103322218715) (lf 1153024867290284046) (lf 139103322218715) (lf 139103322218715)) (lf 141304359002361)) (node (node (lf 846764701413228684) (lf 9372062967922403770396) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860061) (lf 135803646296144) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 891816091050278944) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211569)) (node (node (lf 1351717) (lf 8265006135112823734324) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 846773490995822600) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523702319) (lf 936857586761334844) (lf 8523702319) (lf 8523702319)) (lf 3391859))) (node (node (node (lf 1188963496369373188) (lf 1116988374764159022) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304007577765) (lf 120952453488648) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104422856248672278) (lf 1153030365654286348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68726792364093)) (node (node (lf 10738671766) (lf 963880281621315608) (lf 10738671766) (lf 10738671766)) (node (lf 93696104730989123072213014) (lf 135802974847002) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 6051252716781923729434) (lf 69825498701855) (lf 69825498701855)) (lf 9482761497348356702400)) (node (node (lf 105014166282395) (lf 1080962877890134056) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 720652908340805640) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789605) (lf 9445723845626832846880) (lf 15369789605) (lf 15369789605)) (lf 3375425)) (node (node (lf 6641602578041397330052) (lf 9372062987713613070400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 129755660517384) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023669) (lf 1062963874557165648) (lf 2023669) (lf 2023669)) (lf 711654507528044572))) (node (node (node (lf 94568470126724) (lf 1035945571703898198) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702695) (lf 1112479277309526028) (lf 11879702695) (lf 11879702695)) (node (lf 8120868889) (lf 936833390257324046) (lf 8120868889) (lf 8120868889)) (lf 139104664395965)) (node (node (lf 981886983952621714) (lf 8486529178191163850776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543157) (lf 990890335050367008) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 7674638252865355120666) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 53328528777241) (lf 9371954888128416448552) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808193998979228) (lf 114354578112520) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8120999977) (lf 936857585150722084) (lf 8120999977) (lf 8120999977)) (lf 3539287)) (node (node (lf 8486285992611741450374) (lf 1144050658216755320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15705260238) (lf 846753699786244108) (lf 15705260238) (lf 15705260238)) (lf 7852564533) (lf 783709907710230552)))) (node (node (node (node (lf 1106053) (lf 109961632940060) (lf 1106053) (lf 1106053)) (node (lf 102266259734690) (lf 98415686025224) (lf 102266259734690) (lf 102266259734690)) (node (lf 132505178595529) (lf 8117288045344570212364) (lf 132505178595529) (lf 132505178595529)) (lf 2039929)) (node (node (lf 14161207443) (lf 8264843990133075312664) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 135800423710734) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967070875) (lf 846773490995822606) (lf 14967070875) (lf 14967070875)) (lf 70927023841377)) (node (node (lf 6241624093) (lf 7896071240443822080028) (lf 6241624093) (lf 6241624093)) (node (lf 12819325083) (lf 936852081955274803) (lf 12819325083) (lf 12819325083)) (node (lf 70925010214945) (lf 7674584212968361459744) (lf 70925010214945) (lf 70925010214945)) (lf 3211553)) (node (node (lf 123708011454609) (lf 9150593961442522431532) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567457) (lf 990879885126008840) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507057873069) (lf 999907980739330096) (lf 132507057873069) (lf 132507057873069)) (lf 3178861))) (node (node (node (lf 1351813) (lf 1008898685172187176) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 96765009592328) (lf 11879686309) (lf 11879686309)) (node (lf 14295916691) (lf 8707655913298387664908) (lf 14295916691) (lf 14295916691)) (lf 17114816731)) (node (node (lf 14429642899) (lf 1080958478769815576) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 129749620252686) (lf 1466531) (lf 1466531)) (node (lf 139103322218709) (lf 129755660517390) (lf 139103322218709) (lf 139103322218709)) (lf 141304358904033)) (node (node (lf 990895282853224588) (lf 9371954882630858309662) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311917) (lf 999913472794427443) (lf 68723839311917) (lf 68723839311917)) (node (lf 106993846205060452603936802) (lf 8707709967489032486944) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3391797)) (node (node (lf 55528894341157) (lf 1135039059573309492) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 999895880608120840) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1648386739964330030) (lf 1153030368875511868) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3449251))) (node (node (node (lf 106507) (lf 131953476108340) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 135804584968200) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951430) (lf 9445669791436188024844) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224768189)) (node (node (lf 12349341849) (lf 1117002668952191000) (lf 12349341849) (lf 12349341849)) (node (lf 1515671) (lf 1112503467505221658) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664186958) (lf 7674566195271317061658) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3547567)) (node (node (lf 855771900802187414) (lf 8265006128515753967656) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557138589) (lf 108861046489096) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547813) (lf 891809494248849444) (lf 16443547813) (lf 16443547813)) (lf 3162443)) (node (node (lf 8412526040113556504708) (lf 1117010368754810966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442438) (lf 1062963868517138440) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2007219) (lf 8191345275000580702288) (lf 2007219) (lf 2007219)) (lf 109962437615656))) (node (node (node (lf 81605370723245044522893318) (lf 1144037460319125600) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416622125) (lf 846753703746043916) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956272664) (lf 1153006175592333326) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445872513900345000124)) (node (node (lf 33537319477275) (lf 1144046256949018648) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622745) (lf 806241101328810020) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 891816090647625754) (lf 53332690051105) (lf 53332690051105)) (lf 3244303)) (node (node (lf 10625756967207516225564) (lf 1135039058768003112) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 140746078404616) (lf 8523358271) (lf 8523358271)) (node (lf 197920146898984) (lf 8117504231320823922724) (lf 197920146898984) (lf 197920146898984)) (lf 3178845)) (node (node (lf 26940786647049) (lf 9150593983432754987092) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465167) (lf 999876089398542348) (lf 5436465167) (lf 5436465167)) (lf 16712114389) (lf 109961364504600))))) (node (node (node (node (node (lf 155653) (lf 1035911486843437080) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 1144046261780856928) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966989007) (lf 6936669403027247153164) (lf 14966989007) (lf 14966989007)) (lf 16443547861)) (node (node (lf 96767761850508) (lf 1144040758854008934) (lf 96767761850508) (lf 96767761850508)) (node (lf 1369129474381430828) (lf 936825696293617676) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8255152219) (lf 936836688792256526) (lf 8255152219) (lf 8255152219)) (lf 8658083935)) (node (node (lf 33537051025421) (lf 7084306414808068325404) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416524441) (lf 846775148047990832) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 9445579727140221845530) (lf 53332689952801) (lf 53332689952801)) (lf 3195157)) (node (node (lf 106113677910161) (lf 7084360466799689891884) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 108861986127880) (lf 12953575583) (lf 12953575583)) (node (lf 16846266603) (lf 9445723847825856102436) (lf 16846266603) (lf 16846266603)) (lf 3342685))) (node (node (node (lf 1335443) (lf 1116978479159509020) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 84665818103816) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 891802895568371724) (lf 132506252353737) (lf 132506252353737)) (lf 1153058410315284664)) (node (node (lf 10182836931263069306884) (lf 6862900447727854010392) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 7084346957107568115856) (lf 135801497583630) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 68725987057755) (lf 1062946276330831886) (lf 68725987057755) (lf 68725987057755)) (lf 70926889590881)) (node (node (lf 103914386186381) (lf 131954818383900) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 1112510066856788028) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025113761) (lf 6936768493214165762080) (lf 123710025113761) (lf 123710025113761)) (lf 3227941)) (node (node (lf 8265006124671624741008) (lf 1026930677881012270) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268019740704) (lf 846766893925957640) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139104127590573) (lf 8707800048277673082928) (lf 139104127590573) (lf 139104127590573)) (lf 3342701))) (node (node (node (lf 1543626759) (lf 1134999474738790440) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 13287972872) (lf 11611185293) (lf 11611185293)) (node (lf 761941) (lf 8191201122429109239820) (lf 761941) (lf 761941)) (lf 2072701)) (node (node (lf 204823) (lf 7084360455804573614104) (lf 204823) (lf 204823)) (node (lf 93091568025198314593337380) (lf 806232304564568090) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008927827197329564) (lf 1153035862406725646) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141303956250817)) (node (node (lf 52229017165851) (lf 1080958479843557416) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1112518864292118608) (lf 68723570745373) (lf 68723570745373)) (node (lf 1053968771944571042) (lf 1062958374448889888) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3359035)) (node (node (lf 88255274414894044227608580) (lf 1080987068756918336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14295834757) (lf 990895278289027080) (lf 14295834757) (lf 14295834757)) (node (lf 141303419117745) (lf 8191345264005464424508) (lf 141303419117745) (lf 141303419117745)) (lf 3539325))) (node (node (node (lf 1206988890263601156) (lf 131954281414720) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1433647) (lf 98415686041612) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 9445732841830971326476) (lf 8120885333) (lf 8120885333)) (lf 141304224719069)) (node (node (lf 85232590957989897410068490) (lf 9150539907251877609496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564839) (lf 806241101060374560) (lf 1564839) (lf 1564839)) (node (lf 122610245099679) (lf 6936714446720102334490) (lf 122610245099679) (lf 122610245099679)) (lf 3260681)) (node (node (lf 1318945) (lf 131954818482216) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 1152998479010824200) (lf 139100905971869) (lf 139100905971869)) (node (lf 135255434215622) (lf 9445525689442251440164) (lf 135255434215622) (lf 135255434215622)) (lf 3178833)) (node (node (lf 11342766243) (lf 1117018065336205412) (lf 11342766243) (lf 11342766243)) (node (lf 647179) (lf 1062971565098647560) (lf 647179) (lf 647179)) (node (lf 2056371) (lf 9445795929609149972560) (lf 2056371) (lf 2056371)) (lf 131956428505155)))) (node (node (node (node (lf 155655) (lf 1143997877900525592) (lf 155655) (lf 155655)) (node (lf 101166412513444) (lf 1080990369707769956) (lf 101166412513444) (lf 101166412513444)) (node (lf 184724396580942) (lf 8191048000041778364428) (lf 184724396580942) (lf 184724396580942)) (lf 1040503)) (node (node (lf 114361021759633) (lf 1135043455203901560) (lf 114361021759633) (lf 114361021759633)) (node (lf 132503030849705) (lf 999897532962947084) (lf 132503030849705) (lf 132503030849705)) (node (lf 8255135771) (lf 792723697592205326) (lf 8255135771) (lf 8255135771)) (lf 1153061709118619870)) (node (node (lf 4093911069) (lf 7084324429206577840156) (lf 4093911069) (lf 4093911069)) (node (lf 11585104751533025091634) (lf 936847140595564592) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510321697) (lf 8117504225823265783834) (lf 6510321697) (lf 6510321697)) (lf 3162395)) (node (node (lf 123705863938201) (lf 7084387488397454164012) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 1062934181702746120) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 7674692308155511570480) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 73733) (lf 1144001176435408926) (lf 73733) (lf 73733)) (node (lf 33538393350157) (lf 98417028366344) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080987069898670280) (lf 8707601870102859120652) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8389615675)) (node (node (lf 10182981059645553131524) (lf 900812294651707416) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8855301943827497287824) (lf 16577511438) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12839492372788973043740) (lf 990895278289027086) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 14167680482238421467232)) (node (node (lf 121506840682637) (lf 1080990364875931676) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 1112518862949941308) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474209) (lf 8191147090228696973344) (lf 141302345474209) (lf 141302345474209)) (lf 3309863)) (node (node (lf 15235063971) (lf 7084387492795500675124) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728433) (lf 999889283538255880) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135037413930598572) (lf 9445723854422925869104) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3285391))) (node (node (node (lf 108862792450183) (lf 864786795630952494) (lf 108862792450183) (lf 108862792450183)) (node (lf 15906218125) (lf 114361222430728) (lf 15906218125) (lf 15906218125)) (node (lf 134155184283858) (lf 990900779068653580) (lf 134155184283858) (lf 134155184283858)) (lf 70926889492541)) (node (node (lf 466969) (lf 900825488791437336) (lf 466969) (lf 466969)) (node (lf 1098981675520925874) (lf 806241100657721370) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1826911) (lf 1062971565098647566) (lf 1826911) (lf 1826911)) (lf 9482770506747171569856)) (node (node (lf 52228882915343) (lf 8264925063722461151272) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187765) (lf 1153051258992459884) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693605) (lf 9445669802431304302624) (lf 7315693605) (lf 7315693605)) (lf 3277117)) (node (node (lf 125905692598437) (lf 1117024661869101120) (lf 125905692598437) (lf 125905692598437)) (node (lf 14228717700) (lf 114362497499144) (lf 14228717700) (lf 14228717700)) (node (lf 140753663295664) (lf 9445732868219250393148) (lf 140753663295664) (lf 140753663295664)) (lf 3211649))) (node (node (node (lf 85771571798148) (lf 16107765904) (lf 85771571798148) (lf 85771571798148)) (node (lf 3154436111) (lf 1112473779751305228) (lf 3154436111) (lf 3154436111)) (node (lf 8120885273) (lf 792718200033984526) (lf 8120885273) (lf 8120885273)) (lf 141304224522429)) (node (node (lf 981871590655615122) (lf 1080987066072563736) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023591) (lf 936847139521822752) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161129118) (lf 8707601877799440515098) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195149)) (node (node (lf 35736342749209) (lf 1080987067146305576) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 96760244584456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121016421) (lf 8191201135623248773156) (lf 8121016421) (lf 8121016421)) (lf 3293521)) (node (node (lf 15503515811) (lf 136355549610104) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 720652908340822028) (lf 1794255) (lf 1794255)) (lf 9224480056518695862450) (lf 711652313672171544)))) (node (node (node (node (lf 548883) (lf 783712106733486108) (lf 548883) (lf 548883)) (node (lf 15772016813) (lf 1144050660901109880) (lf 15772016813) (lf 15772016813)) (node (lf 184724396580942) (lf 6936696424625011425292) (lf 184724396580942) (lf 184724396580942)) (lf 2089207)) (node (node (lf 221203) (lf 6641530511643681980440) (lf 221203) (lf 221203)) (node (lf 106114751766697) (lf 98416625664014) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853147) (lf 990882084149297166) (lf 14832853147) (lf 14832853147)) (lf 1148555360443547838)) (node (node (lf 51131384602653) (lf 9371720694350722990108) (lf 51131384602653) (lf 51131384602653)) (node (lf 12685107355) (lf 1062947930162167856) (lf 12685107355) (lf 12685107355)) (node (lf 8657838161) (lf 8707854079378573721626) (lf 8657838161) (lf 8657838161)) (lf 3326235)) (node (node (lf 106113677861009) (lf 131954818514988) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 846764694902669320) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 9445579739234849751088) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3228009))) (node (node (node (lf 303109) (lf 837761899331797032) (lf 303109) (lf 303109)) (node (lf 59927477723173) (lf 135800692178952) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898621072) (lf 7674638245168773726220) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 16980599003)) (node (node (lf 10268893319) (lf 6862963498122637312024) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 120958292295694) (lf 417811) (lf 417811)) (node (lf 123709890977949) (lf 114362497499150) (lf 123709890977949) (lf 123709890977949)) (lf 141304359002353)) (node (node (lf 990879889489084556) (lf 1080956280149180446) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977645) (lf 135805525344364) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564941984) (lf 7674692299359418548256) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309873)) (node (node (lf 55528894275619) (lf 1080969475765305396) (lf 55528894275619) (lf 55528894275619)) (node (lf 7121298999747529801888) (lf 108863462703112) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8523669551) (lf 990900782289879100) (lf 8523669551) (lf 8523669551)) (lf 3424627))) (node (node (node (lf 1188972292462395396) (lf 1144009972528431150) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103915728511117) (lf 120958292295688) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609976631495) (lf 8117504218126684389388) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792889672658419772)) (node (node (lf 101165808427158) (lf 1008916277895102488) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515699) (lf 936833390257528858) (lf 1515699) (lf 1515699)) (node (lf 69825364451415) (lf 6493974574551758274586) (lf 69825364451415) (lf 69825364451415)) (lf 3162371)) (node (node (lf 122606352326811) (lf 7084387486198430908456) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 738667307118723080) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 8707863089876363362336) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 8412526040113757855906) (lf 131955624050772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575865450695) (lf 140750776958984) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2056437) (lf 999920076843630684) (lf 2056437) (lf 2056437)) (lf 1008892084880957468))) (node (node (node (lf 9961593097067773902854) (lf 131955757809750) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819243183) (lf 806241099718197260) (lf 12819243183) (lf 12819243183)) (node (lf 8120967193) (lf 990876586591076366) (lf 8120967193) (lf 8120967193)) (lf 139104127525053)) (node (node (lf 1286173) (lf 1080989265095852056) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1112510064977739808) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 8117360110635189665818) (lf 6510338141) (lf 6510338141)) (lf 3326221)) (node (node (lf 53330676293661) (lf 1080989266169593896) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 120952453185544) (lf 4362592315) (lf 4362592315)) (node (lf 197920146899044) (lf 990900780679266340) (lf 197920146899044) (lf 197920146899044)) (lf 3211609)) (node (node (lf 1384489) (lf 8265105231896812109908) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 108861046505484) (lf 1695823) (lf 1695823)) (lf 7852433461) (lf 810731505474502680)))) (node (node (node (node (lf 1204357) (lf 954848892573876252) (lf 1204357) (lf 1204357)) (node (lf 128654538801314) (lf 76973799997448) (lf 128654538801314) (lf 128654538801314)) (node (lf 114912858284177) (lf 8191075021639542636556) (lf 114912858284177) (lf 114912858284177)) (lf 991349)) (node (node (lf 14161240211) (lf 1080949682676662296) (lf 14161240211) (lf 14161240211)) (node (lf 106114751733905) (lf 90163376324622) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698569883) (lf 108863462703118) (lf 14698569883) (lf 14698569883)) (lf 70927023841345)) (node (node (lf 51131384569869) (lf 8265006121918684200988) (lf 51131384569869) (lf 51131384569869)) (node (lf 16845856923) (lf 936852088599216188) (lf 16845856923) (lf 16845856923)) (node (lf 123710025212113) (lf 8117306070738196004896) (lf 123710025212113) (lf 123710025212113)) (lf 3244321)) (node (node (lf 7084274890716363292816) (lf 9298167914032467279916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862469153) (lf 999887084514967560) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104127639781) (lf 1062958375522631728) (lf 139104127639781) (lf 139104127639781)) (lf 3195245))) (node (node (node (lf 1105927) (lf 1026913083681701928) (lf 1105927) (lf 1105927)) (node (lf 12685025453) (lf 135801497583624) (lf 12685025453) (lf 12685025453)) (node (lf 14698602707) (lf 9445525676248111906828) (lf 14698602707) (lf 14698602707)) (lf 17114816699)) (node (node (lf 10671546503) (lf 9297933715856727310360) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 129754385448974) (lf 1466515) (lf 1466515)) (node (lf 123709890928797) (lf 140750776958990) (lf 123709890928797) (lf 123709890928797)) (lf 141304358904001)) (node (node (lf 1302559) (lf 6641602578033813061672) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 999913478498795600) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 9445579730438756728864) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 88253503491431971867082756) (lf 1144046258828066868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602263833815416992) (lf 1062946276330831880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1648386739695894574) (lf 8117504244514963456060) (lf 1648386739695894574) (lf 1648386739695894574)) (lf 3187075))) (node (node (node (lf 122891) (lf 1135006071808557108) (lf 122891) (lf 122891)) (node (lf 130304812884133) (lf 129754385448968) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951382) (lf 8191345237617185357836) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139105067180253)) (node (node (lf 1269787) (lf 1144024266716463128) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 990890334647713818) (lf 2023609) (lf 2023609)) (node (lf 105784551419033653416149022) (lf 8117288053041151606810) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3383707)) (node (node (lf 999887088878043286) (lf 1080969474959999016) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139101174472885) (lf 936825693675814920) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008066820260004) (lf 7674638258362913259556) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195211)) (node (node (lf 8412526040113757855876) (lf 131956429357152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 1153035862406725640) (lf 14027399367) (lf 14027399367)) (node (lf 2023635) (lf 8707854109065387671632) (lf 2023635) (lf 2023635)) (lf 131952669949963))) (node (node (node (lf 97317584773261) (lf 131956697333860) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622121) (lf 108863664783372) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956256280) (lf 738678302235164686) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9445872513899808129212)) (node (node (lf 51129505521691) (lf 9372062965723380514840) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622837) (lf 846775147242684452) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 7674692296060883664922) (lf 6510338129) (lf 6510338129)) (lf 3260687)) (node (node (lf 10625756967207516209176) (lf 1144046258022760488) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 720660604922314760) (lf 4228341791) (lf 4228341791)) (node (lf 197920146882600) (lf 8191291207615796346916) (lf 197920146882600) (lf 197920146882600)) (lf 3195229)) (node (node (lf 3288670245) (lf 9372062998708729348180) (lf 3288670245) (lf 3288670245)) (node (lf 778319) (lf 1062926485121253388) (lf 778319) (lf 778319)) (lf 16712114357) (lf 954846693550620696))))) (node (node (node (node (node (lf 286725) (lf 131951597060120) (lf 286725) (lf 286725)) (node (lf 101716705222821) (lf 9298276029010826690656) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972615) (lf 891797398010150924) (lf 14966972615) (lf 14966972615)) (lf 16443547829)) (node (node (lf 114359947894924) (lf 136355549151352) (lf 114359947894924) (lf 114359947894924)) (node (lf 1369129474381414440) (lf 1112503466565697548) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241869851) (lf 990879885126008846) (lf 6241869851) (lf 6241869851)) (lf 115457138711704186634616894)) (node (node (lf 51129237069837) (lf 900812294920142876) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622825) (lf 1112492473865175088) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 936857584479633434) (lf 70925010329633) (lf 70925010329633)) (lf 3227925)) (node (node (lf 123705863954577) (lf 8264952087519248678956) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 936833390257324040) (lf 17114341567) (lf 17114341567)) (node (lf 1941739) (lf 9445732855025110859812) (lf 1941739) (lf 1941739)) (lf 3162463))) (node (node (node (lf 89070240841860) (lf 1134992877669023772) (lf 89070240841860) (lf 89070240841860)) (node (lf 33538393350181) (lf 98416625664008) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085524113) (lf 7674584201973245181964) (lf 123709085524113) (lf 123709085524113)) (lf 136905708437688)) (node (node (lf 10182981046451145162756) (lf 1080950782188306456) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 8855301943827497320616) (lf 103366105989134) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839492374438441861204) (lf 1153018270220419086) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889590849)) (node (node (lf 121506572230797) (lf 1117002669220626460) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 999902483382517820) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490593) (lf 891809493980413984) (lf 141302345490593) (lf 141302345490593)) (lf 3260709)) (node (node (lf 8265006124671490523280) (lf 1035937877135769646) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691421857) (lf 108862657298440) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135039063399416036) (lf 9445669811227397324848) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162479))) (node (node (node (lf 2617368583) (lf 810742500590780460) (lf 2617368583) (lf 2617368583)) (node (lf 15906218149) (lf 13288529928) (lf 15906218149) (lf 15906218149)) (node (lf 7852499029) (lf 8707709956493916209164) (lf 7852499029) (lf 7852499029)) (lf 68727732019293)) (node (node (lf 2214797321) (lf 8264952076524132401176) (lf 2214797321) (lf 2214797321)) (node (lf 103916265447589) (lf 1112477079225761818) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232520860) (lf 999920069864292366) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141303419248833)) (node (node (lf 18144022421519) (lf 9297933724652820332584) (lf 18144022421519) (lf 18144022421519)) (node (lf 95507501207548606221221916) (lf 999920075568562268) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876069) (lf 8117504229121800667168) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 125905424130211) (lf 9150593972437638709312) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369576581) (lf 999902477677985800) (lf 15369576581) (lf 15369576581)) (node (lf 140753663525072) (lf 8707854098070271393852) (lf 140753663525072) (lf 140753663525072)) (lf 3383707))) (node (node (node (lf 1206988891270258698) (lf 1116998270368809024) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3288719399) (lf 76973800013836) (lf 3288719399) (lf 3288719399)) (node (lf 5839167513) (lf 9445795892225754628108) (lf 5839167513) (lf 5839167513)) (lf 141304224719037)) (node (node (lf 102815008792731) (lf 8265105198911463276568) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 846775146974248992) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194702) (lf 891802896507895834) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293449)) (node (node (lf 18144022470681) (lf 1117002670025932840) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905906333) (lf 84664140283912) (lf 139100905906333) (lf 139100905906333)) (node (lf 135255434215590) (lf 891816091318714404) (lf 135255434215590) (lf 135255434215590)) (lf 3211601)) (node (node (lf 11745435815) (lf 1144039663100477540) (lf 11745435815) (lf 11745435815)) (node (lf 876611) (lf 1153043558988234760) (lf 876611) (lf 876611)) (node (lf 1859795) (lf 8707863122861712195676) (lf 1859795) (lf 1859795)) (lf 136355548954691)))) (node (node (node (node (lf 286727) (lf 711654512695427100) (lf 286727) (lf 286727)) (node (lf 101166882300070) (lf 1117024664285020260) (lf 101166882300070) (lf 101166882300070)) (node (lf 184724396580942) (lf 8707556834106585333772) (lf 184724396580942) (lf 184724396580942)) (lf 974951)) (node (node (lf 936845490254913676) (lf 1144050654458658936) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 106114751783057) (lf 1062947927746248716) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967087323) (lf 846766893925957646) (lf 14967087323) (lf 14967087323)) (lf 1153061709118619838)) (node (node (lf 6241394717) (lf 900814493943431196) (lf 6241394717) (lf 6241394717)) (node (lf 94905178124558541550665754) (lf 1112510066051481648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313297) (lf 8191291202118238208026) (lf 70925010313297) (lf 70925010313297)) (lf 3195163)) (node (node (lf 106113677893777) (lf 9297996777246626889772) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226783) (lf 1153006175592333320) (lf 12819226783) (lf 12819226783)) (node (lf 1639378441399517284) (lf 8117414165925346115632) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 774711504548495400) (lf 2483101701) (lf 2483101701)) (node (lf 59927477755949) (lf 135800423710728) (lf 59927477755949) (lf 59927477755949)) (node (lf 1008921229322158224) (lf 9445471633052583362572) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523833435)) (node (node (lf 10182981059645553180676) (lf 8264898033328603856920) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 8855301943827363070096) (lf 114361222430734) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12839492374438441811996) (lf 999902477677985806) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 14167680482238152835136)) (node (node (lf 121508719763613) (lf 1117024659453181980) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 1153024870713393212) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345375905) (lf 8707655924293503942688) (lf 141302345375905) (lf 141302345375905)) (lf 3440943)) (node (node (lf 1368227) (lf 1080966177230372916) (lf 1368227) (lf 1368227)) (node (lf 141300197728417) (lf 1062939679260966920) (lf 141300197728417) (lf 141300197728417)) (node (lf 1135039063399366828) (lf 9445732861622180626480) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3309935))) (node (node (node (lf 22541666164743) (lf 1008901983707070510) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915728511141) (lf 114357195898888) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761367) (lf 999907978323410956) (lf 1761367) (lf 1761367)) (lf 70926889361469)) (node (node (lf 2214797321) (lf 8265006119719660945432) (lf 2214797321) (lf 2214797321)) (node (lf 1098979476296319140) (lf 1112485875318915098) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690034775) (lf 1153043558988234766) (lf 53332690034775) (lf 53332690034775)) (lf 9482770506746634698944)) (node (node (lf 86441664369572614550765582) (lf 1080959579355201576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557187741) (lf 76966753566728) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676963) (lf 8191345248612301635616) (lf 15906676963) (lf 15906676963)) (lf 3309885)) (node (node (lf 125906229469349) (lf 1135039060378615872) (lf 125906229469349) (lf 125906229469349)) (node (lf 15302459524) (lf 120959567364104) (lf 15302459524) (lf 15302459524)) (node (lf 1153054011597390000) (lf 9445795918614033694780) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3309953))) (node (node (node (lf 94567664820356) (lf 136352864796792) (lf 94567664820356) (lf 94567664820356)) (node (lf 4228243471) (lf 806232303625043980) (lf 4228243471) (lf 4228243471)) (node (lf 8120967253) (lf 846761396367736846) (lf 8120967253) (lf 8120967253)) (lf 139104664527069)) (node (node (lf 981886983952629915) (lf 9150593950447406153752) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023575) (lf 936836691409895456) (lf 2023575) (lf 2023575)) (node (lf 9371954918370892693662) (lf 6936768489915630878746) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244301)) (node (node (lf 53328528793625) (lf 9150593959243499175976) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 103358119657480) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040425) (lf 8707709969688055742500) (lf 6913040425) (lf 6913040425)) (lf 3342673)) (node (node (lf 11745419399) (lf 139654084493438) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 738667307118739468) (lf 1925327) (lf 1925327)) (lf 8389566565) (lf 756688309945958424)))) (node (node (node (node (lf 548899) (lf 810733704497758236) (lf 548899) (lf 548899)) (node (lf 15772115117) (lf 1144052859924365436) (lf 15772115117) (lf 15772115117)) (node (lf 22549364817) (lf 891800696545083404) (lf 22549364817) (lf 22549364817)) (lf 2023655)) (node (node (lf 679955) (lf 7084252369413516525592) (lf 679955) (lf 679955)) (node (lf 132503030833321) (lf 135800021008398) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070931) (lf 999889283538255886) (lf 14967070931) (lf 14967070931)) (lf 2105473)) (node (node (lf 4093878285) (lf 7822203199355556839452) (lf 4093878285) (lf 4093878285)) (node (lf 16845873339) (lf 1153019922709741616) (lf 16845873339) (lf 16845873339)) (node (lf 6510223393) (lf 6936714450018637217824) (lf 6510223393) (lf 6510223393)) (lf 3440927)) (node (node (lf 123705863905425) (lf 1135017068803883052) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221944865) (lf 108862388830216) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441399468076) (lf 936857585956028464) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 864783497096069160) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 96760446189576) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 8117360102938608271372) (lf 14430150867) (lf 14430150867)) (lf 16980598971)) (node (node (lf 14429659287) (lf 7084324427007554584600) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 135804450734094) (lf 1482931) (lf 1482931)) (node (lf 139103053766869) (lf 120959567364110) (lf 139103053766869) (lf 139103053766869)) (lf 141304359002305)) (node (node (lf 990895282853224602) (lf 6641602572536254922782) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977629) (lf 990906279244038224) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564843680) (lf 8117414157129253093408) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326257)) (node (node (lf 29140078370853) (lf 9298023803242437673012) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545760) (lf 936845484885409800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1648386739964526670) (lf 999907981544636476) (lf 1648386739964526670) (lf 1648386739964526670)) (lf 3539315))) (node (node (node (lf 9740061028098481635332) (lf 864790094165835828) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 135804450734088) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609976631447) (lf 8191291194421656813580) (lf 122609976631447) (lf 122609976631447)) (lf 114852675792889672658288700)) (node (node (lf 12349284502) (lf 1026930676404617240) (lf 12349284502) (lf 12349284502)) (node (lf 1564857) (lf 936847139119169562) (lf 1564857) (lf 1564857)) (node (lf 52232909938719) (lf 6936696432321592819738) (lf 52232909938719) (lf 52232909938719)) (lf 3318163)) (node (node (lf 122606352326807) (lf 1080966176425066536) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399599773) (lf 792710503452475400) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079461) (lf 9445732852826087604256) (lf 134706081079461) (lf 134706081079461)) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 1008923977697722454) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963883583378350214) (lf 990906273405468680) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2007267) (lf 1062970471626932316) (lf 2007267) (lf 2007267)) (lf 1144000075715338268))) (node (node (node (lf 9961593105863866925062) (lf 131956428898400) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 104465417232550) (lf 846753699786547212) (lf 104465417232550) (lf 104465417232550)) (node (lf 1549291054145634328) (lf 999883785980035086) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 9445872513900345131228)) (node (node (lf 2214830107) (lf 9371972893730832941080) (lf 2214830107) (lf 2214830107)) (node (lf 12953526453) (lf 1062947929088426016) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 8707655920994969059354) (lf 53332690051153) (lf 53332690051153)) (lf 3162383)) (node (node (lf 10625612834976808796184) (lf 1080990365681238056) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 122052099031048) (lf 4362592303) (lf 4362592303)) (node (lf 197918938923048) (lf 999907979934023716) (lf 197918938923048) (lf 197918938923048)) (lf 3227993)) (node (node (lf 2751782949) (lf 9150548947436481200212) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 936825693675831308) (lf 6376005711) (lf 6376005711)) (lf 16980582645) (lf 837753103238774808)))) (node (node (node (node (lf 1335429) (lf 963856091828633628) (lf 1335429) (lf 1335429)) (node (lf 128655344124076) (lf 135799081369608) (lf 128655344124076) (lf 128655344124076)) (node (lf 132506252353743) (lf 8707583855704349605900) (lf 132506252353743) (lf 132506252353743)) (lf 1056889)) (node (node (lf 945853788618670227) (lf 9371648634557661675544) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607913) (lf 98417296834574) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846119067) (lf 936845484885409806) (lf 16846119067) (lf 16846119067)) (lf 70927023808609)) (node (node (lf 88521223397517) (lf 1080969474154692636) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 936852084572684348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490653) (lf 8191093047033168429088) (lf 141302345490653) (lf 141302345490653)) (lf 3277089)) (node (node (lf 8264866511433774596240) (lf 9371954890327439704108) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96716463925156082222497824) (lf 1062937480237678600) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139104396091621) (lf 1153030368070205488) (lf 139104396091621) (lf 139104396091621)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 1035920282936459304) (lf 1006706695) (lf 1006706695)) (node (lf 11879686285) (lf 103358119960584) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 891816089708101644) (lf 14430134419) (lf 14430134419)) (lf 16846250171)) (node (node (lf 14429708439) (lf 9371720692151699734552) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 129750358917134) (lf 1482805) (lf 1482805)) (node (lf 139103322218653) (lf 990906273405468686) (lf 139103322218653) (lf 139103322218653)) (lf 141304224686305)) (node (node (lf 18144022454295) (lf 7084324435803647606824) (lf 18144022454295) (lf 18144022454295)) (node (lf 33538661785629) (lf 999913474472263760) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772459235) (lf 936857584882286624) (lf 15772459235) (lf 15772459235)) (lf 3408183)) (node (node (lf 88255274414894044227608610) (lf 1080969476167958586) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 1153018270220419080) (lf 680003) (lf 680003)) (node (lf 141303419347153) (lf 8191291220809935880252) (lf 141303419347153) (lf 141303419347153)) (lf 3219847))) (node (node (node (lf 221195) (lf 864793392700719162) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 135805524606984) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 8707854071681992327180) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105067180221)) (node (node (lf 85231410240267290920763402) (lf 7896161310237346398232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564851) (lf 1062947928685772826) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664121374) (lf 8707583863400931000346) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178761)) (node (node (lf 999903581619609754) (lf 1008916278968844328) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557073053) (lf 990868890009567240) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 8117360116132747804708) (lf 1892455) (lf 1892455)) (lf 3260747)) (node (node (lf 3154452519) (lf 1117015866312949856) (lf 3154452519) (lf 3154452519)) (node (lf 13960290502) (lf 999920069864292360) (lf 13960290502) (lf 13960290502)) (node (lf 2023603) (lf 9445723872015111913552) (lf 2023603) (lf 2023603)) (lf 131952670171176))) (node (node (node (lf 114909770817677) (lf 1144039659342381156) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416605737) (lf 135802974732300) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 792721498568917006) (lf 1794139) (lf 1794139)) (lf 9335178535360133824700)) (node (node (lf 1946378253) (lf 6641539521041959993372) (lf 1946378253) (lf 1946378253)) (node (lf 12953526441) (lf 936847139790258212) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 8117414153830718210074) (lf 8657838175) (lf 8657838175)) (lf 3293455)) (node (node (lf 88521357631641) (lf 9372062974519473537064) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 738675003700232200) (lf 8523341871) (lf 8523341871)) (node (lf 1925227) (lf 8707800041680603316260) (lf 1925227) (lf 1925227)) (lf 3244381)) (node (node (lf 2751766537) (lf 9150593984532266614870) (lf 2751766537) (lf 2751766537)) (node (lf 6375989263) (lf 1152998479010840588) (lf 6375989263) (lf 6375989263)) (lf 16980549861) (lf 963853892805378072))))) (node (node (node (node (node (lf 548869) (lf 1116976280136253464) (lf 548869) (lf 548869)) (node (lf 828759099802173604) (lf 9372063005305799114848) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 122059751022790) (lf 7674539165976971395084) (lf 122059751022790) (lf 122059751022790)) (lf 16443416757)) (node (node (lf 114361021636748) (lf 138554572406908) (lf 114361021636748) (lf 114361021636748)) (node (lf 106114751783081) (lf 990890333708189708) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087579) (lf 999887084514967566) (lf 6376087579) (lf 6376087579)) (lf 141304358985951)) (node (node (lf 51131384569883) (lf 1080956280014962716) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622809) (lf 108863665078320) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 990900780008177690) (lf 6510321745) (lf 6510321745)) (lf 3277077)) (node (node (lf 123708011454623) (lf 1080962878158569516) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 990876586591076360) (lf 12819325103) (lf 12819325103)) (node (lf 1925347) (lf 9445795905419894161444) (lf 1925347) (lf 1925347)) (lf 3211615))) (node (node (node (lf 1089541) (lf 756691608480841758) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 84670381506568) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178546321) (lf 8117306059743079727116) (lf 132505178546321) (lf 132505178546321)) (lf 140754200477880)) (node (node (lf 10182981059645553180690) (lf 9150296712871999160344) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8855234388183685070992) (lf 135802302988302) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12839366271999406669852) (lf 108864268107790) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889394241)) (node (node (lf 121508719730843) (lf 9298113862040845713436) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 1112511166368432188) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474257) (lf 7674638256163890004000) (lf 141302345474257) (lf 141302345474257)) (lf 3309861)) (node (node (lf 11208532131) (lf 1117002670428586030) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 936838887815544840) (lf 106115691323553) (lf 106115691323553)) (node (lf 1080994218402152620) (lf 8191345257408394657840) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211631))) (node (node (node (lf 13355901063) (lf 131952939237420) (lf 13355901063) (lf 13355901063)) (node (lf 12684992653) (lf 16577511432) (lf 12684992653) (lf 12684992653)) (node (lf 14832804051) (lf 9445579719443640451084) (lf 14832804051) (lf 14832804051)) (lf 68727732019261)) (node (node (lf 270361) (lf 1080962876816392216) (lf 270361) (lf 270361)) (node (lf 134702859460773) (lf 806234503587856410) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135028616763703452) (lf 1062970465587003406) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9482770506747171700960)) (node (node (lf 34636831121423) (lf 9371720700947792756776) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714830349899919687708) (lf 1062970470351863900) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7315693667) (lf 8191291205416773091360) (lf 7315693667) (lf 7315693667)) (lf 3522875)) (node (node (lf 125906229436579) (lf 9298167925027583557696) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369674885) (lf 1062952873400696840) (lf 15369674885) (lf 15369674885)) (node (lf 140753663525040) (lf 9445723861019995635772) (lf 140753663525040) (lf 140753663525040)) (lf 3441023))) (node (node (node (lf 9887652997285959254020) (lf 1135012668878323776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4228259887) (lf 135799081385996) (lf 4228259887) (lf 4228259887)) (node (lf 8120967255) (lf 720660604922314766) (lf 8120967255) (lf 8120967255)) (lf 141304224653533)) (node (node (lf 120409073885339) (lf 9150548914451132366872) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023615) (lf 135802974896160) (lf 2023615) (lf 2023615)) (node (lf 8265145767599913156766) (lf 7674584209669826576410) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326217)) (node (node (lf 35736342749213) (lf 1144024267790204968) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 87963077820424) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 135255433986214) (lf 7674692301558441803812) (lf 135255433986214) (lf 135255433986214)) (lf 3244369)) (node (node (lf 11342766215) (lf 131956832010342) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 1153051255569743880) (lf 876635) (lf 876635)) (node (lf 1859763) (lf 9445732885811436437596) (lf 1859763) (lf 1859763)) (lf 1144050653250650179)))) (node (node (node (node (lf 548871) (lf 756690508969213980) (lf 548871) (lf 548871)) (node (lf 101166882300068) (lf 1117024664419237990) (lf 101166882300068) (lf 101166882300068)) (node (lf 22549241934) (lf 6051252709085342334988) (lf 22549241934) (lf 22549241934)) (lf 974935)) (node (node (lf 1204243) (lf 1144052853481914492) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 1153019920293822476) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853203) (lf 108862657298446) (lf 14832853203) (lf 14832853203)) (lf 9445881521099733975230)) (node (node (lf 33537319477261) (lf 1080958479038251036) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341499) (lf 999897535378866224) (lf 12819341499) (lf 12819341499)) (node (lf 53332555735073) (lf 8707800036183045177370) (lf 53332555735073) (lf 53332555735073)) (lf 3244315)) (node (node (lf 123705863938193) (lf 8265006130714777223212) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325167) (lf 738678302235164680) (lf 17114325167) (lf 17114325167)) (node (lf 1639370194860933164) (lf 8191201142220318539824) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195235))) (node (node (node (lf 106501) (lf 783718703803252776) (lf 106501) (lf 106501)) (node (lf 59926672416781) (lf 90163376324616) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080978823360086160) (lf 6936768482219049484300) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17114833147)) (node (node (lf 10268893331) (lf 1080956279746527256) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 135803645329422) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 1062952873400696846) (lf 123709890978005) (lf 123709890978005)) (lf 14167680481138641207360)) (node (node (lf 121508719730829) (lf 1144046257217454108) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860077) (lf 1153057306910392380) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942032) (lf 9445525687243228184608) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178801)) (node (node (lf 1859747) (lf 9297996781644673400884) (lf 1859747) (lf 1859747)) (node (lf 106115288670369) (lf 1153011673150554120) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523702375) (lf 9445795912016963928112) (lf 8523702375) (lf 8523702375)) (lf 3342703))) (node (node (node (lf 9740061028098481635332) (lf 131953073455150) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318390243469) (lf 135803645329416) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376054807) (lf 1062958373106712588) (lf 6376054807) (lf 6376054807)) (lf 68727329366109)) (node (node (lf 101165808427158) (lf 1080969473886257176) (lf 101165808427158) (lf 101165808427158)) (node (lf 1098981675319574692) (lf 108863664898074) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825498701915) (lf 1153051255569743886) (lf 69825498701915) (lf 69825498701915)) (lf 9482770504547611443392)) (node (node (lf 88521357615255) (lf 7084360464600666636328) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472891) (lf 693631310173929480) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681061) (lf 8707854082677108604960) (lf 130307497681061) (lf 130307497681061)) (lf 3350935)) (node (node (lf 125906229436549) (lf 1144046259633373248) (lf 125906229436549) (lf 125906229436549)) (node (lf 15302557828) (lf 122059079008264) (lf 15302557828) (lf 15302557828)) (node (lf 111830139851395718072385586) (lf 990906280519106640) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 83572547936280))) (node (node (node (lf 94568470151309) (lf 139651399680126) (lf 94568470151309) (lf 94568470151309)) (node (lf 11142112670088899641358) (lf 806234502648332300) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6510256153) (lf 108861986127886) (lf 6510256153) (lf 6510256153)) (lf 139104664527037)) (node (node (lf 981886983818403986) (lf 9371954879332323426328) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361316282518) (lf 1112503467907874848) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 891809493577760794) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260685)) (node (node (lf 53330676293663) (lf 9298167911833444024360) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298010295745849426076) (lf 13287669768) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121016361) (lf 9445579732637779984420) (lf 8121016361) (lf 8121016361)) (lf 3408215)) (node (node (lf 15503581351) (lf 1135043458961997944) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 792710503452491788) (lf 1925339) (lf 1925339)) (lf 8389566517) (lf 774702708455473176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776900026302492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115119) (lf 76969236594696) (lf 15772115119) (lf 15772115119)) (node (lf 123709085573321) (lf 7674566187574735667212) (lf 123709085573321) (lf 123709085573321)) (lf 2023639)) (node (node (lf 10403111059) (lf 900805697581842456) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 98417028366350) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846151899) (lf 1062939679260966926) (lf 16846151899) (lf 16846151899)) (lf 70927023841401)) (node (node (lf 6241361933) (lf 900825489059872796) (lf 6241361933) (lf 6241361933)) (node (lf 138001394393243) (lf 1153057306105086000) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838113) (lf 891802896910549024) (lf 8657838113) (lf 8657838113)) (lf 3178785)) (node (node (lf 123708011454617) (lf 1080987067414741036) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567473) (lf 936836688792256520) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507057873125) (lf 990900781484572720) (lf 132507057873125) (lf 132507057873125)) (lf 3342697))) (node (node (node (lf 1155205) (lf 109962438246440) (lf 1155205) (lf 1155205)) (node (lf 59927477723149) (lf 98418102239240) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 8191147079233580695564) (lf 14698586323) (lf 14698586323)) (lf 17114816747)) (node (node (lf 10671546515) (lf 900814493674995736) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 135804584968206) (lf 1532083) (lf 1532083)) (node (lf 121510733455517) (lf 122059079008270) (lf 121510733455517) (lf 121510733455517)) (lf 141304358969585)) (node (node (lf 990895282651873420) (lf 1080987066475216926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 1112510068198965328) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214430625952) (lf 8191201133424225517600) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3375413)) (node (node (lf 55528357437477) (lf 9298167918430513791028) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933595480224) (lf 990888681219162120) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1648375744579616814) (lf 1062958376327938108) (lf 1648375744579616814) (lf 1648375744579616814)) (lf 3252619))) (node (node (node (lf 1188972293469052932) (lf 1008905282241953844) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130304007577741) (lf 122052099334152) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 8707800028486463782924) (lf 122609976533143) (lf 122609976533143)) (lf 141304224768221)) (node (node (lf 101165808427158) (lf 131954818351128) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515687) (lf 936833392875012122) (lf 1515687) (lf 1515687)) (node (lf 69825364451359) (lf 891800697484607514) (lf 69825364451359) (lf 69825364451359)) (lf 3416479)) (node (node (lf 122608365609119) (lf 900825489865179176) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 846753699786227720) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676901) (lf 6936768495413189017636) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 131955758268502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035941177416278150) (lf 999913472794427400) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007251) (lf 1062971571138560094) (lf 2007251) (lf 2007251)) (lf 131951999082526))) (node (node (node (lf 9961593105864873598986) (lf 1117015862554853472) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450033) (lf 846775145632071692) (lf 1450033) (lf 1450033)) (node (lf 1549304248285167640) (lf 1062934181702746126) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 9445872513900345131196)) (node (node (lf 18143888236557) (lf 1117024659184746520) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622761) (lf 1112518861070893088) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 9445525683944693301274) (lf 70925010329693) (lf 70925010329693)) (lf 3211535)) (node (node (lf 10625756950164884652056) (lf 1117024660258488360) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 129749619949576) (lf 4362592287) (lf 4362592287)) (node (lf 1621361843396968488) (lf 1062958374717325348) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3277145)) (node (node (lf 2751782921) (lf 1080987070099095636) (lf 2751782921) (lf 2751782921)) (node (lf 663631) (lf 990868890009583628) (lf 663631) (lf 663631)) (lf 16712114405) (lf 864774701003046936)))) (node (node (node (node (lf 1204359) (lf 1008892088102420508) (lf 1204359) (lf 1204359)) (node (lf 128655344107682) (lf 12012601352) (lf 128655344107682) (lf 128655344107682)) (node (lf 123709085573265) (lf 9445453618654073847820) (lf 123709085573265) (lf 123709085573265)) (lf 991289)) (node (node (lf 3557007385) (lf 6346391613663047041048) (lf 3557007385) (lf 3557007385)) (node (lf 132503030800529) (lf 135800692178958) (lf 132503030800529) (lf 132503030800529)) (node (lf 9224371956933029675162) (lf 990888681219162126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023808577)) (node (node (lf 103914654638235) (lf 9150449837458353291292) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548349) (lf 1112503469786923068) (lf 1548349) (lf 1548349)) (node (lf 123710025212065) (lf 8707601881097975398432) (lf 123710025212065) (lf 123710025212065)) (lf 3326241)) (node (node (lf 8265006124671624773784) (lf 1135039059036438572) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241712) (lf 1153009474127265800) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507057823917) (lf 8117504237917893689392) (lf 132507057823917) (lf 132507057823917)) (lf 3260781))) (node (node (node (lf 1543577607) (lf 131952670801960) (lf 1543577607) (lf 1543577607)) (node (lf 15906250925) (lf 103366105989128) (lf 15906250925) (lf 15906250925)) (node (lf 981902380739747986) (lf 7674692288364302270476) (lf 981902380739747986) (lf 981902380739747986)) (lf 16846119099)) (node (node (lf 14429642887) (lf 8264925054926368129048) (lf 14429642887) (lf 14429642887)) (node (lf 4094107701) (lf 135805524606990) (lf 4094107701) (lf 4094107701)) (node (lf 139103053717661) (lf 999913472794427406) (lf 139103053717661) (lf 139103053717661)) (lf 141304224555201)) (node (node (lf 18144022454287) (lf 900814494748737576) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 1112511167710609488) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772475619) (lf 990900780410830880) (lf 15772475619) (lf 15772475619)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 9298023806540972556346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 811075) (lf 108864268107784) (lf 811075) (lf 811075)) (node (lf 141303419347121) (lf 8707800054874742849596) (lf 141303419347121) (lf 141303419347121)) (lf 3391869))) (node (node (node (lf 1155085) (lf 131953878761530) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 140749501890568) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553853078) (lf 9445723834631716569100) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139105067049149)) (node (node (lf 85232590831888008332066826) (lf 8265096191712208519192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 806234503990509600) (lf 1466535) (lf 1466535)) (node (lf 123710025195735) (lf 9445453626350655242266) (lf 123710025195735) (lf 123710025195735)) (lf 3211529)) (node (node (lf 999903581619609750) (lf 1026930677478359080) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 103915996946589) (lf 999876089398525960) (lf 103915996946589) (lf 103915996946589)) (node (lf 843875) (lf 8191147092427720228900) (lf 843875) (lf 843875)) (lf 3293515)) (node (node (lf 6912548903) (lf 1035953272043389028) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 1062970465587003400) (lf 745551) (lf 745551)) (node (lf 2056419) (lf 8707863116264642429008) (lf 2056419) (lf 2056419)) (lf 139651399532611))) (node (node (node (lf 114910844559501) (lf 131956831551590) (lf 114910844559501) (lf 114910844559501)) (node (lf 11215908654132681343016) (lf 936825693676134412) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376104027) (lf 846764694902669326) (lf 6376104027) (lf 6376104027)) (lf 9445872510601273245884)) (node (node (lf 4093878299) (lf 900806797361922076) (lf 4093878299) (lf 4093878299)) (node (lf 12953526425) (lf 1062947929356861476) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 8191201130125690634266) (lf 6510338081) (lf 6510338081)) (lf 3326223)) (node (node (lf 88521357631633) (lf 900815594528817196) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575611) (lf 792718200033984520) (lf 12953575611) (lf 12953575611)) (node (lf 893035) (lf 8191345250811324891172) (lf 893035) (lf 893035)) (lf 3277149)) (node (node (lf 3288670217) (lf 1117024664016584800) (lf 3288670217) (lf 3288670217)) (node (lf 647183) (lf 5903651734897633214476) (lf 647183) (lf 647183)) (lf 16980549845) (lf 1008889889079164952))))))
set_option maxRecDepth 524288 in
private def p31313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c2184f698ca212a23d8c0cd0a1605ea0edc2d10b9e1ec439e41d383b600740e9449f886e127a77dc48f0bd51d0616887570e811c363de870c9cc7161c77d477b9cc61dea7b3c6df1ecb07fc02b4f638dbe2c8e3de86ea96432c8459182ee9ec3072c1044f5f819a03444024f5d80563d127adc039079937ce15b8df29eb312342614f578ca216427aac02903fe018c71682849ea71b7c028431d856e0e2418e4f5190d2218434e88649e9f14442544f4d856e0c727a5c64b0ca2332222ec61708b91c2e38580a50f761c027a4c39505053d1e37587bd0dbe3d1606680509e87090c7a0c1a9043d3cfe08a811918a51cd63a787349e7b03040524f3b886a17aa79cc5d70ced3cde01081d4923311ac48c4f358886129a799c0cd00ad3cc60a184ff1c0d3cbe2538f2d9dc61d92795c54508820f3a3cdc79b0f7a1d92794c0551e4f0294792c6df0e071ef43814f218dd60e540878f209e47064c17f82e507653c863de87191ded3c7e01c83ce9e3b031c0524f1b89ca185c05e845c9e3300bc0158b588e0b1edc3824f1783fe3c5606480578056015a789c1a903ad3c462c383f09e1f16247854f0d87e23c2e2c385ea9e131c2c3dd87169d0f12347434f078eda1c7e3a7871e8f8b185c3e24f0582a63b4a781c09301453c06294842c9c1f014c707879a9dff01f47244efd893203b277dc1af04413b9601a8ee49df306a410c4ef789fe03340bd4ef5835207423a4c7bd0e913bce27b84a89de3110c2554eef803603ba776c3ef044139061218e409dd700d476fc1a91dbd3ba624c80f09dcf1484218474b8f561d2a73ac74f0de50f8e1f183df1ce93b9612180708e3b1eac38e4ee38f7a1dea770c51508293b7e12181d09dbb12342754edb8a32105276cc11309513b5e0148ec89dab144c20a4ed3893203aa3bfc77f0f561da420a4ed1825601aa767c02900c53b3620a82851d971ccc3b54ec987c23aca763c6170c2613ba762c6170c261392761c2df0bce1592760c12d03493afe01480529d7b0c4c076471181ee3a640498e708ccb1eac38846598cb219942f54ebb83f638c275cc2411d6f06a40ea4eb5845e3ace75480629d6309341514eaf8ca208dc08d85911bfa0192756ce950f013aae15d82b900493aa66fe85908f431e2c3d085909d4f141c28a8d4c9d4b141c62d4ea38a0e2f72750c6430b211cce3c587329d3f1db43c1840d07be129a74ece9d1d3e13ec2838de69d3f3a746ee84f31bc13a7627e85130a12376274dc01b00e13a6602c802f0212018274bc02f00ce37f42c74e958f161e82276c30301ad13a627683eb09d13a4e1f683ef09cd3a4605c845a8d1f184c1c5868e9d1f0ad417c82ca9d1b0144745c6f50f761b72744c2d905aa0582743c51f09891d863b083e89d0b018c741c40d1d031bcc3a7876c9cff1bb473ec0531cf71edc37043018c220c02313c6110c4d1aee3de879a87730e1435d83b8861b0ac41864e7985b20b540ac4e77890e052c06f4e758126037a739c673098939c606f8e6f9c021ba23e2c43508b91f0e3c287bb0ec51d563aa87570f851d0e3e287428c4718443114e6d8bfa167433a4e6b8c020b323a2c11918111b5e309862f0d150c2e36b874506150b3e15a82ce82bb0ad417a82ca82b7056c172815c9cd304045ff4e6782ee39963758e638f7a1c6236cc6d90ea91cee30885fb05f6188a2a0c677025a130a1cec2d10a820e7239cc7c10e711a3e31d868e8db71b6c39d82d09cc307bc2b34e5f8c0a0b3272ec613071e1a42164c2b505910b3615a82cc9cb718ac185c2b106153966317868c9caf161472ac1a90435254e05780d483e3069c0f847078f561c1a33fc49301d519ee33f85d30cf5253e481894f0656254a463c617016a10d422d4335919e231c19a889a9ca718442fb88e29ca317f433e8e4f8bbe156a182c611060938262ff867c87470dd41d188e585a2150670487508777184447241eb8c2a07ac2a0856481b3174c2f0844a81a3036416c80d0876f0eec16a83b6860b0c142fc86249c9b0c0c06b82e90415392e16a82e3041528464e58a110d36284a724c12b1c8f00dc0354e45860608323cac0d702ae0bba36ac6d50f29390e12e8e41806a01b2180c3010c4d22b64b68611115a38dc4b64e3f806e0f32396c2d10e5a1ee439f4e3b8c2238ea71ec03700d938ee182862691cf239c17286908f2315ec3cd87bd0f2138e6127806c91cf184c22d85e10d15083e0f485668413082416b820e91c70c1431248df91be238c473846111d938de183862691cb0c1c31248df91ba239423188de91bb119c23688dc9c6b07bc29d85649c6717dc3104e318062089c0318e2f850238b637587bd0e6138ae0ff82809c530bd41da4e278dde38963d5877e9c4700b40fe80529c4316141f84e1f835e17aa70ec24b0b4d386e2e084308e4f1e2c3934e1984d238526fdc0311bf6018e02c80629c2f01fc7094e1580b601d2709c23d00d91ec63e087b09c231c84707c7bd0dbd38361618e0b85a21cdc704c7c50e75381e06281769c0b1ba4701c7bb0de938063dd870a9bff1c343de86f69bfb1e843c586f09bf706fc6fcc6ed0e471edc3914df78a96163a6fac3ed085937ce1c5863b0639064e17f819301ad283e507856d12ed37c60f485649bdf0bc415781b906660b0a6f6c0b508b537ae1788321073d) (ReplayFast.packedGroup 6 0x7640ea8fb385ee0b2a7d8c48501c13e4623f84a69cff11fc7c84e719cea018270fcc3f01e6387c6b38031178239c401e81fd1cfd387e1ff8e1f1f5f098c3d44fad870e3d3270fcbc10f7239c2073c0e70936127470f821e9f57154c2d585ff079d06de2bc81b70ae53ea659180609f4f16ac2ff86789f4b14242564fa3891a3e7e2028e209f3b16ac25f83ce80eb32a41ff80749f37024c08080de80eb01d465443a185de077e05b80bb004901d61d0813b03be30fc03a8bc100f6362c6f586f91cf600f40bf8f9a80eb077c61f80751c8d3986701807280eb0e8403a8f9d0276077c61f8f9f0cca1bec09d8e609f43199437d80729f3f03cc08e8dbf19f53e76242847f19f6054c6de4f9b9dca3e2c6b34f97807a3e5a7ccc54b0ae93e5e064804e9f2b15141e64f938c06156a7c8c4f3094d3cae01981c31e5602aa7c7c09d00493e2e01681f900a538ae37b870d1b7f024c06f45b98ebe1df21d0cca91f1e362c1d0826917823e2437e87331c550e867c78d8b04d201d46df857f03be30fc11483a11ace2f047c486f70dfa1c343d685b90d023e2c0798f909f173e2c6c54f91823a063c67d80930faa1e3c1848dbd1e860fb41f784ea9f1f077c61f8f8d80f617b611e8e3c8743077c61f82231c7901d60ef8c3f1b7e058c6dd812b178201d41348f890dee1bf435d8f8b0afe16442c785ed07413e2e111822900e200d46b34f89807a38620efcca907fe077a761c1a700493a5e2c88e7787ce12a23e6c5510ab217aa32ac4f30951077e32a8dbb03be045c738813b0dd2380c73041f19c02121476180de83bf36fc32a8dbb16322c740f88d8b045e077c3d3c11700c9077e134822f0afe1bc437487cd1d2a1ccc3d68e030b220a0414187bb0b6e385403b86490c8a077c1bb82f30d0a010c16887c683e336fc32a8dbb03e239dc08b86ef1c4a13c474b87a69daf380424280e11d87004c3954e9789e214946e086491d23110c25647d5890a1f4e04980e08f4f36f423f8f3483e319546dd8dbf1b623a4473b857f0de21ba43768e951cf607c42c886491b820ec40cf80c10f4d07c608b82351ace06a41118bc1007a380c70a82630432395431e83ef07da39842bf805903e236f423f814b0e5633ec3e9831909a21a4c3ea4e9181e63e1a73bc1171ce32f043d9c02900c119563d986549cc32f046f5c03d00e5239e1178ece8f6b08bc3d747a7978200a40d9c03d00a1005e0d980168eab00f470a46558f4e32a21d0c7ad0e660a0c14085b906f20bcc34d862907421d5432a47a78f6a1ebc3d3813b00ea1ba470187b68f4f36fc3da80750f4e36f43e687ae8f832c8c3d7c02f00c51e9e6df87b500ea123428f82690f8213ac34087bb0f4e1ebc59186ff11bb018c0008e148f9b1ba470186f10f5a01642bf82690f76385403b84d7001e1caa3e0c4051b611efe0a5878f0f7b002c03947bb8afe09a42dc47b9807a1ba47018e148f6f09a403b47b59b7e08bc03a87b387fe32a23cac0b10f291c4602e87108f57016474b47a5805e39c23c9c22f1dad1e3e02e8e768eb3184c473460f88e62372228c60f08a11a16305868481c7017407140dd80ba0372070c05d01c1037e02e80de80ef016c03b42c3855e0b0a03cc05b00f101ce02d80728eaf0dcc6f5406180b20182032c05900c9019e02c80668e8f1d5c3a3474f8f721d62168c7b905a11ca63a787288e271d3c38947098e9e1c2237fc74f0dfd14e63de85388e7f1ef439f47218f7a1c823c5c7c10f7d07863c581e08f0b1e2c3e6474d8f161d323bbc7ab0eed1dd63db87928ebf1edc3ba472b8f761caa00bc7bb002d1d763dd87a48eb71eec3c245cf8f6a173a3acc7b30b9d14e63c7853887d31d741f4473f8eb60fa239ec75f07d11cae3ac83e885a31cfc16846d38e7a0b420f0c72b03c1005e36980169cb310f47484e578c26396271bc6151cc138d63088e369c67184471948e38c22238a6f7c6151c69083e30a820e8d17184c34546938c261a4a346c6130d19189630886248c43184431046918c261a4204ec2bb01390b2e15a82ca8ad318542b445638c2a158a2f8c5f11bdd37c630a8df08acb18542b245678c2a159a6f6c6171bd9116630b845888b7185c22d445f8c2e117a2eec5dd1d851ea61228e5680eb362c03a8f77187d1e263d487ab0f1139c602c80fd012639c40334efb8472395203acca91df62f047c380f300ea36fa7a9c23903a901d6014803d019201d46b382350dd7018c370c6eb0f7a3d4a03ac029007a016458f8b1b1efe014436f86e10f7a1edc37586f900c6088c0d4849300ea01cc131813b0432395433f831b07da026c7864f7f807211247bec559079d3bee6548f7f1f0d243e3418a128deb124477d43af8c3a22120f8c4e708ae01645e0803d0052018437487bb0dea01cc09d807504c61bac3de86df163e2c6c7be805100a603040f9819f074e0a5c1d782a105de248c487804907a208d40f88d669f0f00bc02c8bc100c200f47b847ad8f161eb27c2c3dd07993e0e34185b89f03152c2ca4f7f81fa33ea7bec05b0dbe1bdc0288073018204ec0ce4f7580b23dd2768c07b1da13dee2bf85b89ef3190c2a285949eef01ec7244f6f80563dba7bac0291ee91b9e3a786e69eeb0184379c6f30e9e1db42074f73824219fa7b8c6eb0f7a1b7c7b7c0c900a13db62fe86769ed7)) (q (ReplayFast.packedGroup 6 0x1ba2874c22f0b21439e09d81a2a1cb045c8648e27094d438e23f83f50e7d4386283840ca0d303d483450df81ee08bc03250cf9646380c8678060a1bb1a0c26e50db825e094c03750d9803601aa86bc30304153aa675480669f3712147cd50d58496434e2c2821ea1a3110c73f50cf800201ca866c0ef2197008c10f50c9805e045c03043e3818a03d404980a50e02380c70083e2a18f0c4c07750c58d221a2c16a85d30c45430e0f78564a18318c431983f0a17f006401081d8a17b04ac26150bb8d9e1b342fa88e29bfb00c42a58dfca17314a421850b786fe3d324f4c19106b20ed24efc6010c6a3d3416a83870f520b224b0c9df12ca25842b5895e93bf27a42b8856f13bd27a64f4856d13c542d61fc840f210a3852859c07f00dd3bce23f8ef2a16300c411a8062a15f0fdc20750ad847206a41f784930922395410f82731e9942ae1278070a1530e4434950a78a1a102a852c6430981428e2be86430b5138e601a8e38a1430fb474984e507221a3284fc1210926130a84ece8b1bd5426e73a8e9ea13300a484bc11100c1425683e840ca02f04ac80b50938c861312848ce610db90fa61f48e25094940162d685a70c624012837ce7f08fe41ba847c6670a5613141f785a4a11b13042c0c5830b021124845c4470bd5422606480a4a10f0ec415650858dfe1db2841c13f00e54206287840c8e531ca43d1507f8ec6102a83ec6e70ed940fe014903ea0f7199c26050799d02018283bcf2d095941d60148dfd8b1e37f4031506b850201dc830ce030e5d417e28e84c49c3310141eb4e118932057a61fc3cb07aa0246223845a80eb01d461f809101e6391c0458c3f012203cc82f4dbb8c6a3d32699ce11037d33ee0f982a699531b9c0294bc1892e41aa58ec497092a41c258cce950e791e2e1ff80728ee30334830474187fe386239cc12500d51b663248511095918ee31d80a48ca7131426185ff0c6217aa31dc00b00a115860499042871718ec1c5868c84cb1e2c32941f584ae01b20f0c435089502466548cfb178201d46998dbb018a00f481a802b16322c747a286df0dca1b8c221850b0e061c743bb80a5015a05dc3d8847508f6004404a809105e2051c228861d0c361dbc3b887390db21d04161839f03ea09942b081e0a06b052427c9034a0e7127424d90718a9a154c2f5506f9c4a0fa2836cf9120521bfc3c1506b8b120fc267dcc3f19f6049461f803700e2391c03a823d01150f8e01e83e299f733ec5e080751a6632a4834c02b007a3d1436f86dd0e1a380c1f150678116391a832c13f1bd5418e092905ca0c300f481b505f806e417611e8070a0b70af40dd50598afe163a82bc5fd0ab530fe61f8ca8a0ab1234710505387f61caa828c7090f05413e011808f03ae0af4051504d88ca05da825c43d08b93e4627c8f90a093002c0525047891a1302822c6df16461eca22ac455087d1d1e229843e838f071c01245cf8e8e173a821c1432083121c06f503f82123f547a2503d83d60f6281dd00707e140e6242813f01be3c2678481768e23121409f87109e8f00f47a34fa1890a04fc7d080de9e3b110c78e5037829213fc81ad029206705dc38e86faa0631b747019028a05f0124177502987fa40a2816c0d10fd10f8e09f83e300e540ae04980a4a0530524039502780e638140304f5383523d4a812c40507e13e1e06880c50fd130fe61f80751a6604247c3502385f2035a810c0cd0365407e5918e98a03b13dc2524e1f806e2c6e125807080eb387c58d8075203700dc038407580ea092c58d501984ba00d4038501780f6095c03750158e0e1bba387c7050e1d404e11380628a8706bc2a14017802e02aa808c14b0f49403e138821aa01b0ff40a58076a01714ac2625009835a0092803c583200b16042f54fff8f5206a410f838704ea0b5c0f28ffea00718141675001812603f43c74fff83a207542aa82ca9ffb16fc33385a89ff7008c04781d101530af40544ff98dea17ac2c183f09fef169c2d586670b953fd630e86aa9fe7127418d80ee9fe308fc2d34fef807a3afc7f6c6dd1c063e227e9c3fd1fa53fae10488369fd3008c0ea4fe78aae3d6a7f2c2fb05953ebe11381f91f5d3f8e24884931e993f867678f631d7d3dc67b88ece9fbf098c7eec585047e086a7d7cecf1b631bb473d8f149b1715342a983c10dea131c6b3c59b07e12c6e6d88c3f178200a4654803d1f5e359c0fe80530dba380c5e0803d00ea387c1ff8f891c2a01cc6c582630b0a08fc10d8023003a06bc7d58b1b1b762f046dec03d1fad2c7e24d85ea963704ec58d8b1f0cfe1bd467d83f1029610146de4faf9f5e2f027edc5ab096a38827d7c03900ea155c01e83ff1f5e1d5437c8e7b1d7e07cc0ff8d8b04a23ada7ecc0fd1b7d3f5e01481170dc3032437080609fab3d8c0304fd3829601ca7c2c0390aae3e127e8c24b00d93ed61228fb49f9f2c8c0334fcd8cce1692794c24b1c79387e6548bc1007a387c08e8cfb012601d40798fc91b163ca473e8d669f970bdc30382ca9f9301ec7e3c2571c793f1601c8557079d3f0e36886cf1f8318bc3494fbf871618ec3494fbd8a7615927ddc3ed0b4d387e6548e1f00e93ee621a845a9cfb07e473e8f8987fe3e2273ec03d005639f437c4fb78cca0fa2794c0350056155c1e7844103fe03247944fb58072155c2c281a91f56) (ReplayFast.packedGroup 6 0x487621584b90b513f6e064802b00ea3f6c2028cb11b96443c27d82692272364c11f921c9fb73a6c2098b2f165a1124803921f03fe07f46c98d6f0aae09447ed521f80ea2cbc5968449200e0fc478a907d091a43d46e54e9b9f8a35bc0fe8e9b22aa01d478a8e7b0ece43d47d18dca9d373f146b781fd005a104c5978b2d0aa6153483890070dea196c26084f11b8201d41f883f3196200f484a80529b8310041f84413891e104c6e085a388023882209c4471f8a35bc658803d03fa00b40298e7b0ece00f41fc848f088e45e42098c4709e23a6c89885a30981487674d8c46a36307f48d8521b880645449095219988e40fe01e903ea42f0f6c21551b39a7600dc03580751dca35bc723807b179246cc6c952158a061032909cd3b1b8e42643768e7b1a7600a4810521187f2420284ec3fd00e53a6e84e8d3b07fe3a6a84ec12b20353a6e01e8e9b213a3d7274dc13b027e340c0928e9b0cfd483e2018430a41b04243b8520b807a46de8db874088b310d422c505388fe414a904c3db1b71481e2a582350062018c902c6f11d2a41628d2c40323493b0e0248ec2a40714b403e8430a403045c08a8bc2a3ff1a44347838506d947f666a814b1a6d47ee07e810118b947e63038e8ea3ef12f41b342c98c020b228fac12d23d547ce2fa8620a3e30fe4730ce610f6547be701800f00e547b6842900c9bf337e40e051eb8cd61312822c029007a411402951e985ee18140e682cca3cb17ec8f251e785a21a12021c043008a0b428f2c2fb0c491d2e3a586eea3c716fc8f0c6690b51477e73d804ea3bb19cc2d44e73825a39ca8edc10900cd476617f80d2a3af0a1471680648f1317e41dd41578d12055c27545bb8b761e2426c51d58dfe1e328e9c35d076d418603b9061050547460888064a39f0a041798282a39b091c70c51cb825e46b28e4c12500e1404e0189012a38f0fe401e81ff22f147167c48e030ec642ba863c493218d470e6f783d6a37f123420191be9d7b124c0938ebca38339ec78b46db807e1b6a8dfc51b09d546f618487d2a3770454033515f844a457a8dccf8904d246ba8dbc6f9236b39ec7b7511987fa44628d9c1f9236300b48bd51afa0c20a02037c24700dd46b601a91ac80d701f40354259806a096403651ad84b201c2703c10d1c0d46ae0f2820ca35339ec3b38ee0a34f41f420a51a58a4610b28d1c767234339ec799519f818e05da18cc31904313cb679684a8a33b407c20a519ba03e103a8ccc043028a01ca848d09100a1465e09d80c1033d465601e8f5ca03f407c3b2519390da38d43fc51919c6a236a8c7c68310dd3cde06488aa9cc7006479b45df804207ac1eb45678d06281a2b1c5630ace177c7318f1105c612647a6518d8a76158a8c5c6830c3a27c28c4c055230f3c9405151858c3a21b28c1c2192303008c077517f827603040cd517d8582216a8bdc3f9007a103c83e8052a2f3103c83e8ebea2ef1d9c73d8f5c9d830ea4760414f812e053c0755175895245ce71380648aab096c2c291528a9f15542a785eaa2e33a0c86450f389ea43ca8b7c65122db15fc754516b85f203528b4c3f70821459e189821ca2cb14540669124a2c719cc294812d0b5613142aa854f0de91f1e1228f408d0b1f1c342516184be01ba8afc3950509457603f8e38a2b7121407d80dea2b3044c27c847f1ed1455e0878066a2ab0f6c1e4515383520c4c10f51518a3610b28a7c22f00c545362ce914b8a9a154c37a84c0a293161c32951478a2e234a764c22f1d91451605e845aa2870f6c1e54e71895239c43c15141810210ca21fc49908a6026c21f513f8a4216f4215513d8bfe112a89dce6f00c141ee246851d20f544e60149124a05f011c817513789da0ba47225135822a042469c5133891a10142725131806e0f3a48bd08508211b6e02086da921b245c14b890ca25f1c74896c769081944ae7418060a25342547b75127807a3dba449c2c11125208e17282d501ad207614482189037208c40d84631039449601e83f9212a0142891c06322432c8c3b290aea23f00f40594297852e0eda88ec5150819446e1fc840ca233052c6f55117822a44561188066a22704ac037510987221a4270cc12f00e1264622e8e1908b526363e68f1e931700f48488052931329a4545814b14c5260e15b82b522112606096836c8dd71bac4c8898906422632375c6eb13160cb44c146eb864e0cdc4c040b380521baa057c0b3015e0092888c3f91c29443e1fc8e8d807a3a3470a510d953a00f4518510b825a19ac2645109825a0eb4335836aa20f07ec4b9510587f21efc27d907e8f7f380470183fd0f7d440e3328768a2031bcc03150ff83f60b040e150fd807a2d6287dc0b90049358615c81af0de9355e30382cc93b308dc11a8d5693ab27546c882311ac1275611582271ad911ce2fc862488d311cc23488d308ce2362234c46b08d22772239c9d511a211cc4ec43a384f607741d150f987f201da87bc2d30c4943d627d90f387ea104a878c1ff03f62eb2495c56f125527f61f78071003a087a3e0c7c1050527e61fc840e93eb011c1eb47c18f821cc24f9c03d2169237e0258eaa8c1f024c237d00d1bfe1e3a232c8df0c1e11bc234846513f111be4fa846f13f9183e238860f08d627ca877c96313c215c44f550ed88864392875c57f07ee1caa730c03d1cc2))) (q (q (ReplayFast.packedGroup 6 0x8b494dc651253315fc2c84eb7806a090c75b4e9782263a5a8d1d1a3215d4a5e2818c60a52b06a412082c503b14a4e1a884c4a523025c012528f856a0ae40eb4ecb881e3b2c140528d81620bba7a4c22d1e914a2e01181d09eaf08b47ab4dbf81ea36fa942c48525091dee0bd877b09594a2600880aaa50f0494772528581f6129a941c0b1012e19fa0bcc39b0a0a05e293dc1a924f54a068758762a4ff025c078527d821605ea93dc31304820862385c0c50ac203d4049870aa4f3050c24384da9ddf49e414249fd848e0c4c09189fd1dde01c293cc6bb0e6149de24980eca4b7017492d527586260db2939c65307e10e0e1c183b2a4e30e6c142526f821e05e2936c511073205e20e7c0fd0212045c66d41c7839e071a7f4c01b1fd149ae15a82b903b149a61d48370a4cf0fbc2d44d35822e045469a5265890a11fc5c44be589ea14345f24ff18b0a3fc26aac4f50a1a3552931c61507b1498612a91dc9f2304447c8525f8b4a0fbc260525d970a15845eb525b890e1caa924c20524914966242847f1a19495e15d82b701dd495668d810519a1379e28185191bcd053607080dd090e05323a5c5850b490d16033874b06892c7e0d48fac893b127458f4fad843e3eb410d525381fa01824efc1d913be16aa3e1c5850f8549461f785aaa49f1d94879524d8c3a11ea925c4f12255492616281d2a48f0fb42d552458c2e02f4177524385fa082a920c673025a3a1a7c1c0fd01b916c61fd8f8287c30f842d8516f846e45ba87fc03321fd0e8e17983a29f4303ec7d040e787de039a81cc0fb20713b5e02e8ed683e301740f851ff8dae47fa46ec3f911b9404624390109bfb08d46fe523f87ee429a757c0591d5d486e015921a82af14940ab51578052455a1f1c02b07c5276611789d893d30bd44f44539877e14e2818c249206144fe201913ea2a709048a9510b8a56442a4efc35313bd1f5608087d48f8f16143e3523d806e0f2a2a1c5870a85355e17c8d56816b02d43e24e598c2e396291dc5eb058e0762447c68310d3223443486a5111d48e60408e1aa46f100c2918e1aa46b124c09084c4a467190c2634381870209d2918c515223546ce33991b29f6311fc26d47c38626432c07445b188fe13d42d890f30f861372159c3a903410ac615982b11f6148be29d8df0a45b1c1c3718f6ea457123428f84c29b732c8c6dc52298e0a1c6a913c7090ed9487603f8e3ca4370acc1579219818a028a90ac527085548262489070a367124c09384c6a207054c88151a184760c3c1398218a207126408f80eaa0631614187821c9793097c03641cb83962f22815c00b0e321c0c0524f9f8a3610c274fc5c1085d3a6e1348e309b9b0c1c3114db98eca27e26c9d01f1dc135be28a919e9a7732c488185609a0712647cf44b189620fc2658c3f52429311e2268478965f00f4814487f88fe12a243dc49307e121ce8d086ec8be700f48188f448ac303d42b0429784ba16aa0f4ce9f0dce1c2431d41cb988e07a40e58d03052e34ec08e91b2852f07a414b8075243a465465845cd8ece39ec7b241e9852e0fdc03a41cb8396311c0f487631c06173469d807b19623e246c945cd83d21d8c70190651961104e2f98e0c87a303d481541e9852e103c03a41cb83d20a5c20981cb0b9a21aa0f4c5ed188d072e6238e3d047a0a5c2098db9188e38f46c985cd03fe20fc10481cb1c7621ec442856b10fe0f440f488731c8a11ac4024297988e00dc14b8e171b252cb620083db085d1bf62fc8620852f07fc13b8c47006e104c6e68b2f165a171c2bf82971ade3a6c6588f8907fe1bf43d685b72412157471f83cb1b7210041e989f5086a1f345e0845a852f09dc0d88229041220fc4a1807d052e01a469d8cb112b6241c1ff826902ce41aa67dc5451eb5311e90d8cfb2432364c6238029082637348a786ed1cf632c401e81ff1d7d48962a29058a43701d485787671cf63dbc01e8cb0a433020469d9219196133ee623921b00ea104c01492251b2617141fb840f0eca2c8c0318223196227cc8bd826319f548968e38cb0a44700a4910c2352245486e6239209244235bc01c83cb1eb615642a88db9244610041e989f5086a32c422d91a52435488e2008b2f165a15940248ec307aa10e42f58bc11cb1488620992071b99487e2a283c8a43b39ec3b3911ca42701fc7e3512d81a21fb2209c4131b71444e24684031c41372e8da86ec9b8f129c1fa8e252259104e2098dc71b9601d428391131f8a35bc0fe920d882a41f478a51138826371c6e580750a0e11048898e9f0dce1c2401580c90c75444e8898c470826371c079810d236746cc65851138826371c6e580752137141c7d3d0c9022e110c84d4dcb9b960f6c2008413165e2cb42ef8585043e0fc410d83870c7e3d3424d90711f4e0f227edc58504353a6e1348cb09b97092c1ed84011fce35bc2098dcb1b2607e4111802d188e018c3768e7b1f2e32c26e5c5c104ae10bc6238081242632c2209cb2f165a104c74d8449200e3f6c20083db1fce444c90e85c104ae10ac62385290a3634ec6e5920d1961487674d8fdb08020f6c90e842b095e388290ecfdb07b63f9c6b78d9303f23a6c5978b2d082611248038401222603242cf8209079a006445583d520aa231a889cd6f019248742e08d93041207fc49f88ab044e0344623807d2225) (ReplayFast.packedGroup 6 0x4fc16982b905c20adc0678891049e00d440e932891230adc15a889100d2229447e8a31018a228c44f83291141229615c82b7147e08640628291114923f616082331269224615a88fd1122031451f82c11461436e15c82b7056a436c097825306ce0a3410c53d587f24f548328a18a7ab380c28a92b4a7a74f349e053d19c0638043de525782760adc15d8a6314d2052407884991515384616e82e1056e0aec0748e1124ad2d1615c82b50aae076256dd02902760adc15d8adb1dd22d129e5d3cb279f00dc755803b273628aa8bec65122f94f3615c82b7047e434a910c03124414f2e5368a2b152e4f2c8d88adea79700a49e581f322f54f2e01c932904464b929e4c0f3022e03f457893bb15854f1e0fe8f14a78b00bc89553c3824a4eea9e0caa115c628dc9dfc02b22c946d609393ba8ea300ec0124743a36a1d9a186c62b0ea21d0c18680db02654ef612f8070a777124c92b53b9819a4ede0fe8056a5ef4bdc5e1504381ee410a9dac23723190026004800f21d54dae9b58c28a7671c5c0bb50439c024af40099042a717044c9c553b19d2a4292623c55d0ade311c1ec53af9f72131a9d6c53f0ac94eae2eb85e5086a156c1e451e78c5a479a9d4cddd09f237829d3c23b230546360149122841f083c8c681eb03a9493e1f584c6a1c7438c92753a5a0b24e8e74a876b215d4e861a5815ca72f16fc9cb50a59efe00e41e785450aa2163437a90a4a73f143c8b8539d8c8612b2829c3ab20a548fe91f879b262548262479208a7373dbc9ccd07d215d4e5e33385aca72b0c4c1b44787828615842438786a727466c5ce5391846a476c3768705021200c41609373015a0044220921f1bf127b636b89eca71f1924981538d82324e2e32884aca307124c0939182a713401c99a51db805e476a9c3cb230eca43d29c2c7290b1d489e28a80c70816489c9b9478d8f1a15829c1c1170f4e4e0671390d0a6ff040c9bec03122294dee3b490f28acf18742b352798b7e3fc23c6d2790e271c4c3c6537988d6200a9bbc4d30b693ff61f68ffca6eb00bc89145e18bc219da9b1c54b26c54dce019810b26e30b0405141c1858207026fcc115058237e4033536f8f364162535ca6b14d20bba3c3c70d0f0e13729b6c50f09ea306a9b5c683185933f607e8cfca6d304cc40853679cbe0da27c1c0931f054d96339904ca6c708d42bf87aaa6c319ac8265283824e4a0a6f3c50f1bcd4d7e2888dd8a6bb042407e8cd692230cdc48849e793d6279c2b78962a6b7045407e8b80a59f4b3c680810f19b94d669a68fe8a6af3844077524d8a2649329aac50924994d4e21182aca6a3098c154534f87fe42429a6c20504060bba18cc27306311ef609f87bd22b54d2e9a5810f0236353a9a5cd39022237129a4c2e905ae034a9a3c121029d4d1604d80eea6870c4c1b3404d8376002c02680a2a647042499151838626460a785c493025a0c4c4c080ef0cbe19c4011809b1e16087a5f2cbe517ba14045f05341847e16a299fc5c11fe13bce3268ef2a67b0fbc263533b87fa42427acc51b1eb14ce61fe8db4a46f020491b533784e640c299ac6730b554cce2c29260a663098c0f982a4a1bb0ffc243814b21b94cbe98a879b1da94cb61c4815ea6570eac1565329856a0ae40e85327a0f227e2863c127218d4c962e18f6aa64704545c953218c864c0a8c0c31322ce08641f79180a63f39ec810511b80c62c8c3b286e91c060fe49758deb02da446a98ed01f19614c6e1d582a490ef1a047a8869f0d4221da98cc2b705720882349cfc32176238c2e98692a62f0ec42e182a8a62b192c94c5249849a4922758c3a91d6139ae1b68e6b06cd4c4e3249298a62309341524e8f8c0a3a3a987ce2509553ede02c84871f6e4002986c26324f54c2e1a9821ea61340bc22b83d8a60f080c13882a2a60b14a426253038afe1632980c11500e9424601e9090a5ff11fc25252fd846a08dc6465281a50242ba97dc3e709494be61f5842ea5ef11fc5e252f586122602979c239043d4bbe2bf92eea5e3045475452ef8c963aca976c5451d714bae76792e99ec606ca96ac3a925a94b9e30886130d9d4b961fc9100a5c7054c08f83131df94b86760916b016302c40d252dba5b6132296fc2350f4d02c605881a0a5bb190c36852d98b864b6296dc7890da14b660408432a5af127407844338a5a10ca96ac24d055945be08d916ea5a703f463852d184720a927a7c1111e9d05e607b814302f13d3e3248f4e8c1b235c3fc842911a5182e305860d0b69413624981270989411e28d90469ff7006c7fd446188c2413243fc4f910fd4b3e08180f71a714b3634086caa4ef048493b52cb875a047c0cf52c7822e1924754513b81ee44ec96352c9892603c2963c0f720854b16717914ea5870fdc95b52c1825a1322740d0af1d02404a95fc58904354af61fd925aa577032408080a4a573454c189811f07de03b295bc57f0b6d4ad61fb907e89d3185c30984e8a56708b43288594a56309041b652af8ca2041c25446b58d6a395a1b5c37104220daa829c66b0da13c0e07c80c505823c0a369c57f20a50c2e18586d2a55b042c052527d818e49f2955c86311124aa61c286909d431104092849300e23a8426352a78a8617aa952c13b09b93a861118ea0a54707cc79952a18cc6130294fc4f51735417e246905ea53b)) (q (ReplayFast.packedGroup 6 0x4c6624c8153023a03ac00d8b1a83d3110c0f447bd8e1a380c3de52578b020fc2908c01900923ef41e651f18b0a0fc458e8ff0a2ef16148b0c5870ab501be097806ea2b704a403751518806454288dc1531ee5443e17f80d4a1cf0fdc87050e58052019a73bc1232359164e73b859283c317e40f046278c42189c2ea82d70ac9437e62081011805436e43b8878a1ab0ba416b80d4a1a7421420a50cf8aae00e40ea50ab820a018284ec1030456019a7d4c03521551d4601e909c8e2f013438b8fa905720adc15d83f913f21d943b18b231c061d4488690b500e6098c09d931904320fbc111823b01e2019457d8103158d1d463a8826320ff0ae415b823904311d4601c89f90ec6380c1fc82b905761d4470a4fa9a44201327b8c12920313cf607e8fa89c63126415b82bb1ee1384e34684ea969319cc9604b4783fa07ec51b4b458252458256ec1f91c611be609093ba8ccb0adc15a82531689013633286f9009a2c4c13489f314b514361118168809b1be4332804d02da2d2456e850d1da22a3401780fd00c21bb473d912714b5143637c8b4708861be45a3804d16922b7483f8e13151a43243768705005e04040498f3d0cca1be483f8a5b007a2d2456e8b47090a0fe40b690c921ca1ba4278850d1c062d2c03983b121cd41fe33286f902da296c01e807b151a2d2456e8eed81fa3bb25a4cb490df2013452d82b90576009401d816d01e604745468eed9b961eca5a4c6f9009a0ae415d8025007619941fc816d056e03a49dd813b02a62d1c0398b491c0613d483f46f98cca3bb401e83f9056e1f1c9e6894f1096098c70a86f91cf6407c57c91c714dd407e01e8e229ddb1d5451893cd129e212c51b8a1904c63aea774c1fb05012b9601892e48ccb01343328abb143e2b944a78a6295cb2a8415c82bb127a07fc3a88fe08eab0adc3e34665a79a2aea026c04d0cca246c55d4665809a00e40b682b7056a0fe4332891b14b62bfc57287550dee2c8c80987af0f662c4c11180f3168b0ea41b34ae585720adc131821904d208ec5894665809a00dc48d8a8c809b00dc0138665009a2a3453180c915ca443a026c6650072013457f8a9d15f60fe408a8b450f65013633280271dda018c37886ed0e4e39ec3828ee9154a0b0408a804d1edd3dc60a980f0809b00340264ee99dd23bb6113823116064f345944ee98cca00f40138f70968b1ba4701875515cb098c425c5852631199652d82df05ba4f342c28275263105b60b6866515ca212c1348a629097212c3328b45152e2aec1178ee90eca2c8c03290df01e638445494ee9968a3b8454b4b4595ca09a43324ae58cca09dc0b4822315ca2d147748a9691bb1d943b18b231c062372774d0b500024b925a2c515082a407c572c16d14da298c1fc8adb00ee380c3b1911c95b7298c09f925690cf46d40ac484b923605b433282b9056e1f1c2c2822104c6212c53b8ebb15f5212e3328867072a09dc16e82d3076605b42048adb0112212a56dc66510ce0e54466827705ba0b4c1d985a102da199413b8409011a218a51fc2b90b0a0adc11082dd05be09d249ec2231199219e433891b8492233615c82b721a5219e572866502da29b411593c922420192397c24302d105b6332827702da1cba42ec1231c21215607a8d6e82db091c0b4c2df05ba0ae415b8275043105960b4816d02ca246a0b4c8cd02d22252425c2b7056a215442e832d10cd1cbe33293cf04ee0b7416983b30e5e28fc33282770812294c12182130cca0e5411182d305be09dc103893d0812022c4258269143e07e454e4a3f947e1992529c08b1c7928fe451803b154a09a485a472f929e19949e7827705ba0b4c1d988a300760ae415b822104c61cbc85a8aa48e5f0ae415b822104c6087c1118f43114600ec13b82df05a60e54103893d147e2bfc7a4872f1c06444454e4a3f85720adc1108263007607e452d8f490e5e380c8888a1e929f0ae415b90d4927b0adc15a893d129e01a441a49ad8116390249ac337064e26b247ec03704ba2d12452c3e7095519969e093cb27a61992451c0371d5519963328abb143e1c5c53182b9056e0ad415d8037004a00ec11e821900da0a2485781d10ece2a7473d8e228e2f0fdc50f8717114300a4880471785720ad41118235153a00e40e88eab03e60fdc01d91788ccb0fe43328717027e03dc9188765219e1d8a38bc6650e2e289401491648e2f19941fc8e1101e63a6437486ef1646380c38e87650e2e228445188a5027635ba452c81d2102294a451c02922351c5e52d803d23e240a409d87169143088c1fc82371146049c450939f14a522861fc82b9056e2282451c2b9056e28fc450c75504c6086240ec2b705764b2238bc2b705762b747748b488ccb2284701881d0cca0fe438b8a53007a2b6c6f547178e2e22841fc82b90576228c452803b006e0092452ce0305720adc15d80731c2a04ec1318eed01e1228e3328a25007a45dc90848a1903a1b743b19211232a294a0e0c0330381227e1298134903b1c5c33293c3277e289238bc66507f229a492b8e1101e61c5c7018deb14311c5e38b8d6e8ccb20743324891a7a21d8c9084665827e0fe4049889122b619943b49080912341a4529481d85ba0b8406d815927aa20748348a5a903b436c09f881d1c720b4c17082b5019e1fac0628a3f146208f447e481d81ea) (q (ReplayFast.packedGroup 6 0x1bb473d87050c753f061c78fc08d6f1adc4ec49ab867e0cbc4d54a15818a4ab2508c083010e14a4215464187d60fb432049af86460ce419989ae8d2f1a5c5088a15139d3fe62a68ff8a10b00dc1258b1b209f38f4095808a996340a48428cb0a09707fc0fd8ba29e13050c78446978d021a5a824c69f27b93fbe01792529fdb08e49834f9f81024c5a385c02b0e151f0e12487c29aab143c6aa47bb87fe1eea7c8c51f2179199609486649e8f100c7cf4dc583524bca05cc0b920952bae0b68aea968301345a040178066005a2ddc3fb0b7536de01591889b23096c8b1463b805618ea6b6c01b209d194e1f786529a7318dc1f84caf823a01aa5e3c6d50dc911be049810108dd1e1e5e387871b2234e40158caf1fda06ca69cc0c9178d34063829049009d31160ea8fcb03b12cae0ff8fee96533fb47cb47879b6e3e4469c8d6d00ea0f6c3c38b2d0b86072c30e8bc7164b03348c947879ada01d47c88d3900fe31146578bc700521e1c6e28f4721311e1e7c88d391ada01d45e380cd0f0e0f6c200851b085603442e18b248f0f3e4469c8d6d00ea2cac59480470f0e01fc6228caf178e1dc407992cf27de4d2a3c3cf911a72011c27f8d6d00ea10045958b291e024c940e5868307f632bc3c38d0127de2f1c07987709f2336dc8b28c451ada01d4040840107b6372421691a51b8a13c47c88046a2cb35b46b58074a293110c79a905125753cd62838f349adb2f1c6b691491dc234e26b6d1491a721d945918d6d1d3231126b6d1651b8a452469c80cd0ece39ec02b81ff1b221d8c7018d6d1f5204946578d0107f241926b6c7671cf635b40169021195d45968a48d390eca2c8c06687671cf6015c0ff8d91213231149fd8d6d005a45929fdcfa927f303cc0f45149978e45246e28caf27ef00ac28380c9224945269fb80472292006c013803722362f1c6228d010192494c3768e7b036632ba8a4cbc7195e36dc9fb80470a3e1234064802b080a2cac59483f90366424436f86dd02762c8c70184e708a64fe462292530f663404079914920494fe67688f891b214fde65784fb07ea10343b38e7b224e2f1a85ec48d217945968b28caea7e713ec02353ed8a46483a9e0c3fd00b6380c395800f20513c262b0850301ea03147844fa1820a0ffc09f81f10dd2425c00080031f414eae20884411e5d468e01792e49e67002c78ec10d1e391ef63b287bd0ec536d62df866724ce402a6c7c0f31ee932b60958ee4978b103c83e81b2808f011c03a8bc5279e32b2699c02d1a663e5a69bc1ff234507a60158507019207a258cc57f163241622f2c5e50ab5310e11481be808f2f146568d8f1fda011c6218db5178a363c0ff807d1a6d36d66c78bc503fe3ccc0238c4304ee4eac1ed8db4a75738fc7b088369e67011c71e8c429a6f3ccc69b52e98736072a874c57f21d13cf61348eba9b870fb42d24d8f9b86363a780c40107b62cb421685c30a65370e0238c431ad700dc70b45d58bca17542254047805e011c6e18cad178a032467fd2e92191011e5e28d6b1a6e3c040408d8f195a011c67f802b00fa310c79e93c0a6733a2c7b24f019ad634dc6da8dc988020f6c78047b787fe1eda6b5c04719fe32b48348bc4964f0f6c7f34b258396145c3064047808e36d231ec53d0b3a415a023c3db092610041f8804707aa0f4c02493ac808f18f400c80470122450a31ece59092610041f893f3024a0f6c62180f307ae14fc99c80f10c7a116c17485648c7b2c94593863d27da00e46b584010afa10d48aa85451c42372411a87aaa6734ce469b93f3024a310c1ed849308022f1406380f3027602f422d8c3f007235ac9d584f102ee1c6459190e5046a38846e453ab886a4554200842b098216749d553f5817a03c29f9cb25164e4ce49f74f39892610041f893f301de18f479c53f388024fc400f809b08b60f5279cc40127e2124c1f893f3265a0f5c29f8f39098610d43294f398802149c79c53f3a7e20f54996c01f265a19fa79cc4931c423ce29f8c047012e0f5405e867ea7df124c20083f107b637d429393eb0c7a4fb400d80190cfe0f5471080bd1e733ee422d8f39098d4fb61ed83cd2286180c29e908aa7d7124c07680ef0036007c05b8c3ea7d30f4c4fa8fb89beb0f6c20083f1098a130c6fa842b0bfe430422385810bd619dc29e85c31c7e020a99cc493164e2c9429481210986053c223845b267210041ed83f107a614fc3295339995a4ce49f4808100fa2f146c78c43005203241348e8ca7d332b499c8121092614a40a78e4718862f1401780c9212204ec887c19d221e06829f3cdd7270637527a0c2411e8145d608b9174a7cb18744f553e382364df28dec485237927661c7868c93ab27644ea53e1822e4d8a9efc47111ad1a5e5088697142b1a7c50a46978d2e273250ac6a514294f7634b869d138d39ae17085e908b50e9616a83a5070e39aa8d7d1af1c29467e27f919ea703043481a506da192045c9c04f9188fe43b20f7c1ef27591e0e7c8811120da1e0c0008e75212d4f6e123901a9fb311fc27d90ec9cdf00bc7ec8e6f24a54f6620a93d78ece39ec8935061872a41829eac5cb23b94f4e09282572035402e333900aa7a3151489850958a2a42547a253cf807a4e6a9e5c49908060fc2812c4992049097e12f8e18a793097c80d53c18dee3e229ddc26313e5) (ReplayFast.packedGroup 6 0x2f122fec5530bf926862cb9160843b45dc10e41cfa67a477207ac1cf1342302407a8c189a27176c2254cfd87f242424d0c10d1cd1249601789248d4747ec68941eda01206b40f682188d331a8c34c89a099330ff47db4c2f96aa07f46104925822e432480a80ac924324844924bb18926130207cc0f90f0e044c0838cdc964b13ec75340f98f0e353c07c8d12960706ac2f54a0f8396011c2808074834f069c0ea47458e8a283c08b8cfc941f1d1486f4a0d84723be2363c6110c261b1a495c92d1256241a490c9050ade24824bac139259204c23a2c11501fe1d12074d35701d1254e4ba8a0f1419078e0f381e28f1f00ac22192ba833b2c0c5928d231762067402389531c92391c6c680f3023a33b401580930192110c05287011c021e3c64c4953976230bc4a98075033a011c01484fb0192449464c4953964a348c58189531b1a37246c44953985e0674836804685ff18744b2419d97622c946918b03005637fc03a8c99007a0fe406493f71ede42446c686df0276147c5918e49185e3fbc3d98ced01e6446c0ce81a105fe254a6ffc403164a348c2918b031bfe10b2721c13f0f7e4eca592ce43185e2c9403a8c9920570fe48cd4b259b122c94023816307b6031c81d4b25964a36345818dff22a1390e5928d8d1606391c01b8e431b121004776c3db228612ec2164e43964a36345818e47024a33b403a8515193204fc1fc912f10a92c967768e4300ea40ac0238403164a2c0c8b2c42d1e7210ba592c403160644fc2168b25176140de26f8e20a0572ec464c814909f22cbc37d871d1c0d3bb67218eec9e7314842e34e4399324fdc5d84dad80464b5a581cbb1193200f46d68c2f16063f5c6c64dad9932390c03a8dad1761390e7218b031b1a01f4691850b176203348164e439c863bb66ff80749c872ec464c8dad96064fdc6c64b03960601d45d8939b007a32626d5c71f10a92c1632192989607390c617807d19322ec46918b05160636b40238771165e362407986f707b63ce43868daa9c9f052481b902b233d390e6c48e4f00be020c2948c9917622c1458184011dda011c33c8ced0926048484f83f1088e390a776ce4f00be0f6c2008a1101062ec464c803d160a2c0c8b28eed19d9459624685290242427c0a99025260a11242c091bf0c621acc33b503b89fe40b6068860c9c9f017c0434e439e22194a702d233260537fe1ed8d88964b072c2918d230c3a2c926fac149267536be70290289b5b362428d8bb1006e058c2468b051606450c6fa8441024a32641f18cec9b5715846764da580fa390a6cec6211c6617d42d24d2f82921eda0f1c1e3004933fe31b868a99ef0fdc8404ca583ca09d261dc03903523bec11c92bf0b0e1cb63e6898d0bd6181c0ec426f8e5a09ba5dec52b0cce132258bc50f20ee42020e1c585043906f6016804e800b070c00281bc8c7f18fc7d64b15962a35740ff8ba8962b07ec0fe8bb68ba7174c72745939dc61aec2c948918b862242505d30f0f3d25d650589730ad625d2505c5710ade282a454d1fd18fd2246290920e8bfb2c7481d459b87f222422a0c1fd208914fe079901a830343ac95a40eb96463fba036c0eb00da36ac0c0853f1dfe30ea29fc06d1b56150422380eb030234bc2948ca5177a2c5458b859b1b5a19e46ce8cf70802124c090814f07e2194c22d853f07a5166e0c08d2f00da36ac2a08b15162e100c24691db07e216042e3454181d60604697806d1b5614a46528bbd247a0f2484f8c3b19ee19e46d68403091a411c1f8859b0bfa43042a04679a00237fc88c4181a05a3692036cbbd00da36949fb8ca480db36745de80c9094234bc075840119fe30ec01b923d1c7e01f4036806b195e0364301842d085e46942cf81290316060467b8679194a36b46d781cb029619444544cff977a03240158cff19494526049848500564522697cd2f205b40b45de4bc587f22f12816d39b007a3292697d2ad1b4903ae5de80eb187634bc74c86ed1cf600bc8108ca49ac7049c81640eb9ac603ac8b28b2d1b3945966b1803722ca4ab41e55165977a34bc6b1803701d611048b2873919ee1c2c6d692ad22a145962208d2f1ac603ac71e82231b56142c9568e3f0a8a167c6d7857f0b1e1e7c712938b22c9358e6978da50b96358c6d5850f0a6e489e06380d111d5358e6d28d2f006e03ac39c8cf70126391c09781cb07ee38f491382431ac546269b79168987f04340f440eb81164ab46978c3f177a36ac6528083247a38fc301844b087204341ef844307c633dc062802b204203ac36f870301590f7e015931f0ef903ae3b88dad0932142c25684a707be408436e86e31c061c746f587b102760cdc8c480eaa09b05248cf4c3f810641346978037194a2ef495683cb08820f8c67b812523b6367420093f127d64cb461f52ad87b636728edc51b229b100c215504d9a5e2c5458b8421084e10a48a68e3f1eb60f2461d8d63177a111c2248109018a034444b84b707e215f4803904d1b5d4536214842708422c5458b91db079648f401c8c3b177a358c06292ad229a36ba956c57f2099476e58a8b17088e11247fc85c6a09b00bc08482352722476c75481cb0f561bb432185450e0a41341e48cf708820f42929d1df0dd9464e04980ff0149462609181caa2cb091c0e5513b812644ea8b1c0c707a12c7e2c28b1ea17b))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb438280f781261e3a067c207051e017c16982e1056e0ad415c816d05be02145758a4b155a03dc07983c3057604ec2ad8b35236a033c03a80c50fea1fcc194832121ca39940ba455b807a081c14790990dd2380c3c542bb807a0adc15d881d01e22cd424c90991b5e2cea1e1c2b902da0b7c5568aeb051e017c04282dd05c22b540ac813f044220a207bc16d155a2bac16e82e11c222b540ac80f7027e203216fc5dd0bb20b4c312822105be0f0c59683db13ce0a2483f820a878717641698625078a088416f82d300720f0c10589e68573156c04082df05c20884596804b05723aaa2adc55b051e1c5c5258b351b7a2ab22adc28f0df21c5c5258aad15aa143601480c901fa3f540d944e191024de443842b98bce0b7c2b485d905a6189411080390416279c1e183dc851f14341478a8105720f0c1ed83c585c20b7c46f43c385be0b4c01c83c504160f0a15cc50d051e2a0411082df05ba0b4c1708a630572476c54584e101022864536815f165e2b6c40e86f714d61c342438dbe89c31434147822109c22a0215cc50d051e2a0411082b705760ae409d8adb14da02048d292f901e2262215cc50d051e2a0411082b909c32cb453d42b98a1a0a3c540862d07962864531803d00322a1c11082b7057602045368a7b021a031415c8401206a1c6421583d515161c3426f84e11f3603c453442b9807a088408680c51c0e40d4278914d15150a3e14788a305be0b84025428f806e0ae415b82b50ab64f3411e85ed1c2e08645258aad15d60a341448edf15fa0a3c8348ad4851f2d042f185d9056e0ad49e1885d0cfa0a3c03a455b8442178c2ec82b500f63f243328f77052a2cb45a0867d166a01d48be8afc8a1b05b47c68a19279e298a14ac07b1c71081e1038af90eaa0b4c16f820d147e088c589856b146e090c4bf8a72840f06c42f385d9052a156c2c5804d1616081c1ed8b06840f0b7c1698207044214342ee89e68a1b176487b429585be06c416982070442176414a854b009a2c2c1e1862521dd0f0e11085e70bb20b7c16983db0c4a15a44a9429585be06c41698207168e08844b9428f84661baa110c28f0a1a0882147c2210446179c2f185d905ba0b4c15c82e1056e0ad442685c10b861774346862310a20a540d8855b10562a3454789a30786086410f8a6d05160a3c1f683ef12c20da4211867510ce20ea415c221109a170414a88530bb2179c0d8855b05a6170c31182dd0bc61a342ee822305720adc11a8b4b04320a2c1478961084621dc41e88830ada21f214ac853109a1704110822305720adc415829515fd20ae42685c30b82178c2ec8939105619d2429c84d05a617642e186230bba170411082230bce0a7c2138a3f0ab62582415c221044621342e085c31272214c1e182d30bb2188c16e85e30d1a0ae417082b7056a46d410c828b051e28fc1b38a9d02b22c0456f8ac7097a04fc43b882a9273088411182b9056e0a5449c4a3f85720ad401c81d092732144110822305720adc15a89a306d20a3c10c4851909a0884111921c909b4f34110822305720adc42889391682088451f884d0e2e29ba426c22112722d0451f8235109928fe57e82351501268e4d18235046e2bea518c07b1c79268e537823314ed0f0e1d483c29273088411182b9056e0a52429c5e30bb217042e186768787178c2ec82b7056a0da41b3812d0ce90a5601c89a284430a54110885307862a0449c8afd279a481c5a047b98f723b3a1e1c3c3127300e411082b9056e24e44d1d3290516086249cc23904410f0e16f822105a6082c2e085d90bce156c2e186230bba24e44b082d30bd20b8421183db0786117406a8464927317642f3855b05be0b841e683db11bd214e110823d04420ae415b88519c7a0a4410c429590a201340b682210e2e0a542a293a4852b214c53780391cd20a5493548539eee37fa428c2210e2e05b41108f8d109b28648d88a62909703540d1483b85be0b7416982e1056e0aec07884eb14d62a2c0a186830a0a24e22b5c54505be0b4c2a58af9041a39a2110d00905be0b7415c82b7057609d480a856b15420ffc51f8b130afe28dc01e884b107629cc76780290de21ba437687ad1c0639ec039813b04420fb41f780f11596419488c8ae3161e148c27586810b6a15b47cb483b8a8a362441d484b8ad628fc589857f146e41d453990090e5e20ee2f385d905be0b84451804b0ab63eda2b5c2df05ba09d441d856b10962aea2b5c9a51076177416f82dd04ea40242f185d905a6296c13485bd0d1a188c52f856b0846109c42688510d3a214a41dd0151076268c4d28a311432269e2bf858f0f321e8c7018e750e82000403149a583fe46e24d1ca1f1d4e298c4bfd2051d9d20ee80a90090e5e36344bf883b0a964434342483b8b1617642f3855b1b1a20ec2138e3e92ff162c2ec85e70ab63edc554456b934a25fc4d3859f0ad6268a80ac2d305be0832342c26907fe46ba316c5e90bb2112a1bcc3f70afe1e643ae860b0f461cd470182690f761d0403b8283239e0de400484d7008618b4342462987ee15fc3058e0304d21eec3a080770506473c31483790012135c0218684a01328fc2e44fb787b638fa518c5450a9639a45184ea78a8a152c54e8e6980724a3a41ec841107a15ac41d4dff8bb217a422591309b1b07fc0fd8a309b1300d49474d238192) (ReplayFast.packedGroup 6 0x3f408b86a319e6482c63946a3822e02a407e8d0b00be1d1408481e901e60ea44ef85c10d4615fc040802f019231cc1ff92eb21223a346fe82230276098c674819b054600e40d4820513db02bc06a49df821203f40f481170152342c0408b2d1a0d02a607e8117015203240178bc518e527261348adc934f465c03949a3940e282435289c881534dd407e80f3044603244d389a3019200bc85787650ece2f143818e7b1ede4edc00580a918d1269e064802f134e2f1463b49a787ee088c064802f00b24e6c85782350afe4f3c01d800f0eca1d8c3b38c690e561aec3818e7b007206a423e8057004a07cc7f48ffb0a8a110470249a383e64e6402b45cd8192173485740a99f8a155c22080a903a5264e8e08766839f19cc0e7498999e2089c673497f846a00c403186ed1cf6152c0fe887088cf090c0d484671d6d25de1f3858c92a711fc324901c9273048c129901a841b0b8c16a820c891312243e944e389c6451246fc11f0f850fa623f83fb07d1234624691f491233b8c39f90a3095101c612b80708cff2e8c33f8d69112201d49fb8c8c9147031c23d489180fe19fc45188911e023592448c8a301a2484c3c3867f00fe34540638d691122072c33d86491011228e5d1867f1ad2110c03f80371c8e32bc0798ce3090a03dc382877d094e434428488a28cff19fc7bb8d148cff32345d1823d018a00ac8348ce3024a4724859801b00ea19fc09d8cfc919b13d423f8dc69147072c4488046913f100c15d48838882487a440c22f134d217679e819c90a708fc7fe8e2090a308a40ce478f845207e48dc477f8b023f32320c1e510a608321c7c0390f9a48ea163d1190296121c71541e78efe3cd20f1cf151e4a1e3a024c22f0092088c1158787044e347c1c782771a86078c72a8039252a46ac75c41e395ea2bdc01c858707da0bdc0d492951d7207641068df1058e078c0f385eb087a0f621c7c22f009208ac3c382271a3e0bdc57a8af7071e00e43e68d43077310041ed9143086a10dc21c83d31b823b0c9d6438f845e012410e8d4885ef162418a8f40843b2e748e38c88809308ac113827704460bdc2c288cd0092155c2a6855315c2345468c821d071e346c33986f507e2111c92783f3098203cc017924a871f155c4668585071e0fc41f98d17080a0dbc68e438f8aae2b8458e8fd91a390dbe27a9170843b155c68c8ae10aa623342c29071062a197410e821f035a0dbc1dc8d1b071e17f468e90f30eca2c8c3d98b8e8773155c57090710cba154c7fc838f8c820e3c13a436f8b0a155c57088cd20e20c5410f80230cba16a42a980f306de0db47f982f5077249543208ff88093088c17b822b044e155c024478b88061c6624a83f0809334542c282770e3237bc68b840107b60f5c2ef8049043e0c3c13a471995c223342c28fdb038600840f5831520e21c646e08d168e330fac21d83d91a2d1676229853285ef088c2c285ab0446089c115859d0e32346c17b85850c8619a4690885122ce1e2c0f448518e32089c111822b0b3a0bdc68d86691a422334570866f0c86161413b878b03d20c4c10f8023035e06b496b838d04e91e2e08b802f090a142473847198446089c11582f70aab155443e42f785ee3452319c60105950bde13b85851caa06a401c90cf03b20bdc8d5459d8b0a16ac99a866d1a2a00e40d490cf08cf3ecc0ec41e996f61e2c38c863319a621440f48cdd045233441178bff1c7e15642a2923d0f1608b466a8223006e38640ff80d108963c5406484350dca183446886d508ce15ea0f4c63319a607fc4288223158a2b0c2c2887d19a20824113822517fe335471e901b006e38640798cdb110216742d4885d062a41c40f48427084248f421b83f090bb214411185850c66334c0ff887d041233441128cd5044e2ffc71e8037110216742d4821f10ba109c21085df19ad217642882230c66334c43e8cd1044e2ffc01b822519aa386466d901b01e607a60f48cd88b3b21443198cd3044621f4668822519aa1674334885c910316141e685a70b56109c33485ca90fb16143e381a90aae00e44ef48719bf6003475f4867888e3fe242eccdf1c6618744bb485385aa09d2428cc6716f600f43198cd303fe1a12426c9931ec2258a41ecf2f081520ee1258fda905709a43cc87a31d2a0de43ae87350ed61eec14186a122d1207608a93c48c672dec319878b99b24f3c63346338c66335a3b0ce3d113e391a319c4010c662ffc03f83db085a48f471e8e4704a612ec09a46338c6633742bf87611bfa33423b0c63319ba15fc8ae8bff158a2b0c66b840116f60f6c01c8f5b0796177c2a290750ec20f5c4fa878b046e33523c5c24d234240bc9a682c51de91d8601c8def1f7a30ec21c8ec28c6718cc2008cd68c6718cc2e08b2d19ad18ce3b084250b822b145618585047e3fc41f885a90a9a154c31985eb086e10ec66b914300320f523b0c5c108561c661ed8cd68d7f07f468f42c3812e4d62157c2af06ee382c161434f86fe1afc1a783b487430e341d045ef871a4a32161c5ef066e0b0a38bc5f91b991996174820c8bf717ec7f240bf817e43ea316c0af22d5178e1ab8dba8bbb33fc36b85a8852f40642ab8fc50b0212fc14b456b88824f422b4c6950d0627b22adc6431ce10f0e049903885bf15fc1ff87608577148421542b9890a43b215bd0ab056b)) (q (ReplayFast.packedGroup 6 0x2bd67ac840314ed2bae0ff81fd1abd2b8e1d686d095c30b6c72f48518466214231ac6351e852b7e5ef87bb176d2b765c58bdf173a166c5bb4adb82464ef2251c4a30e7d2b5630886130d91199616c866495a30e1c3e341e583ca0e0250ac02b14292b2e0198aca958f0fbc85042e185c22b1a536c58514d9243e096890e91fb09548f148d18a3a234214bc8fd052d26ae19c89aa958704048a44555805e2b0a12dc25b0aa91ad603e91a489c710ec2714385870a1ad2567c01d1fa10c36196830c959708c46fc46f98df23c2a564c02f258d2b1e16c9308958b00ac90c4ac3846e4bba554c02d1e052a86089926c953b089487f4a95829607a21a5c2f506fe0d2c1da43538c0218d41a9867686b70d6c7144a8f86c24c2a546c0291d192a2e016909094f700440dd491183fe2ca2485cc070202314a484c9091222242a53bc48d0892111c2f745e18bae1782539c48502023cd2537c13b11bd29b618982492199297e0a98efc944f116c812845c9423289c0858a10947f187428b89dc945308bc342826900024b121cec30307390de61bc9298944f34d450881191831289631a867c94232844084810d1881284669a8c1286b30d640ae43b385ae3ef217ec30313d9039607283890bc50a4e17e8293076527461ba839e93531234262497f8de60192447d02f07b1222e69c868c90d3014c60443839cf20e0a2d3c5570b4d1a3e01891168bdf2f0478644b58b7a169a1dcc395021e475a1d2d1ed21e50e760f285ee83bb096c9c440b587f23a12059c9ff14021a944e1405380a603f405a8b85144e288c9ad83a5021207a4017811501e602cc339924117120ee413b83a904aa0dc44c08db50e764ccc3478b8d0a021a0c447829f0522268c0ca861d11f627444be89a90196030c1ba81dd07390ee65c28b7f005e02cc9208b8907ea19cc5148a252202088c1dc8989248e3882059cb85171612d45bf822f22020fd476480b3171112d65c283a910d21124445847d091a124425a84af17120fd427d90f50ec61d9c3ad875f12fe2e3450892db07761b2c8548fbf03420a644c04a11833e04ec74484dd0c4a4b324bfc4fb07ea110434a861d249a1bf44e280c1140a1a6c952819e91172e14434890f171a1bf4289861d11162e2428f85c513fd243e29591ea91172e145c586950c3a1bf44458b7d0d2a132c17b85c50d16243a445c23525ca2d92434cb8b22162e34289861d10d2130c263851f0c862e2487a876b0f0a1a0c3554869945228942478491131a48845be4865833e3a2431246a38c3a21a4445869b10c9197e74190128bb708bc88045a59c661bf41e743b98aae19cc1138ac91312131c805858127a90e9607e8117074902d608b80b501fa0e960298b86816b0e9408480fd03d2014c079935b16ca00bc02c80b51d0e4c145c4847d07fa0ee45bf914f0dd2159e701857f0e56003c3a043b98a5202041d48ec1034202c474480d4816b14a4321866b0cbe15fc75a8b7f01020ea476081a1016203546e482d51d121a3424684031eb202d427243a5821203f40f4852900a603cc512935b14522e2c3399241260a4b045c483eb07de12441d285bd171a1bf434584fd0acd0e962158d8b0b4906ce92884c48167190c74340a98b0a09248ee405381e6045407e802f021207a435180c900a602a405983a510fa0ee40d983f307da176c74682631caa3bec1208cec8bb700f452f41b380a60e940d480f3022a03f4017810903d21a8c06480a9016621f41dc80390bb63dfc2948a11036628fc0678a6d12fe15441e086f5098525fe7bf8f1f0a86111c4bf4a6d807233e4120820e8bb70bb417585db00963e3a508cf7f00723d6c21583cb0aa20884223897f0c2e0bb416d861101aa11a24bfc6f524e50ee6294805f080237241ed8f5b00723dfc0408a110aa20ee411086150dea194c6e046158c2e18541e9487d848a21f21d2c6a301e6045407e810903d202a402980b300be25fc5368529080248e42c28dc11b920f6c50882210bbe0e940ce8e7d19c50e96248848f0ce609249288fdb20e20e94175827494db2b3c67c8ad10ce609249828989a41249424bfc0fd131225fa52fcf6f147f00bc36f8b23229e34224bfcce512fe34224c4c0f3022a03f408481e901521a8c02980b31b9202044c48cf5139233aa4c4c03d019228fc6e4808112fe3382059c03d019200bc03a80b3047609041248cf119ce343c8a781f924a502ce01e80c914be02cc6738989046a343c3398585248236d493493351a1a47fc68881fd0e7647a4341861d12f9297e01e8ad915aa0324017803910fa343c0d980b30dbe08bc35d8cf107fe3a341318e5518760fbc22383cf098e1514990405381524b4c02986a3021203f452f81e894d7187427e847894d30f049244a5f98d631bc52dc0811b91014e351810901fa07a408a80f314b6014c294827703fe31b454a8a93248219cc63a930507de123c2488c6f1b2241c41ed82090b4a25742de84fd18f1277e220847a80a703f44ef802f03fe014c36f8b23229e31da52dc0a925a528fe11780b293bf1a8c054810901fa07a408a80f313be09dc01781ff1e2a1b7c591914f1a1e018c111887d1311277e01789df146f453c504d1c10dd9277e294803b04ee03246368a9518ee2a4c6378673248210040ff84c507de123c6c8820907b60f546f688aa8d47) (ReplayFast.packedGroup 6 0x26744c7869b133520966258101180920460c6819909891466412851910224d7c6a3427d9386265c13e896a8e771cec71d81d2904b334c9d48d4a902b3d4443b90db0d522232408c50509ee351228cc5191aaa14046a646c9a3ca1b2219fd3f300e90cf619f833d10b60d0c422433f902a204419f88249087006c94548339e7e01d2352c887110a1a944314831906220cc42146eb8dd626f44d9832d1399225644a8919123d24d649a89a393464124502869b1389261630b9262926b26140e546eb926a26e419089c08d3f280c4ff869f13850ca64d786eb135626d419489be930b26144d889b70666271a4d8c33f067226c24c2c98513360cdc4c749af872626bc3754de78a062e62669cde719a524ee7d5893a87fb00f41fe8f9706633a2c70a432ba0d23392192c3950a063b3217ac03d19610b2641f894312aa01a4483832b064a0cc44a8895b12f20bd416451f9849647b24b7c1fb00d925664b78958a3eb469c71151ed9c7a406c08e808aa3d7143c94f493d844624f44c44f639ec6019a4b7c96f0d3625c27c5c00d1f1533866709119191547a60ff883ea3c70e5c2808ecca3bb089c0fd82491059475e27d920c9dab3c5483e8ed4a39f032488f51c182121eca8ddc873212d3cb624281071e5946d608387bea35f2c8c8d6c05300c11dbe11393828c37187462c42658c3609943b748998062110c44c51ab844e02d28cbc39524dd445e88b87649cdf121c0a58e6ea2fb429c646822b191545de8538d590456359253dc2c1022a29ea853c231214d459e27d80b4a14f089c0ce483d88fe046441e4e898c8640d2565ce8903452266160868f159622643764f2d8c9a3cb4853492f8d3e24ba53dca7b015519565ea847f0ca919b616786070cda131a54ac14915292ffe5ff8730a2c700bc8dd51618c3a330a8a4c0bf08bd005e2208016a28b04a403a512f823e29b20f1c09303c53c96792805697933ae40458bc8a237142423e90eca1bf437c0fd8b52a22f1c0c3908ed8a21b277c89850ff93fe10944f550fba0e60fc2825d04b033943de87b8bb503f62e9a419c32d106543de0ff81fd1ab5437e0ff8c2e8e871d0c20750cd846e1eba851c237045e06721cec1a1034a0e7415450a1822a014c75e8786a11b460c02950798b1a0ce493e45398ae614e40ed50678172119281dc64f0a92163281cc1211d1140d627a92fea04f1214957501d823e0c5c0765015888e3f12804c51317f93ff624692569d0b37cc27745838b063a12451c4431145076e30f861b03b53fee2c2824922cd3fe62d283ae9fe31d9459187b495ab19cc2df83ab11fa073c56a85808d8f199c29592670d8e42342d44fe9a302014a7f2c989098d3f5604980ff01553f46119932e9f9b1be40294fb3931238827cdc493121d3e3e1608115014d3da611a82310f0d3d5e029912a9e8738640294f4184561eba452c6bb1dc619447ab811911493cee04d8f729de7046c7794f2f805e176a795c00b26e53c361168ba29e0b04747824f0b805637d2782c07b1c8d3c0e0fd8ed89e033b446354e0b84ee382a529c24714a524ee167893a9dfb1aec6fb4edf825246b276dc50f160d3b660198119044a0b0453d822505823caa764c19d1d7f04a49ed4eb982524ef2302c60522613ad67728c969d5704747824ea7845208943c34e9796162f0a746c65125f63d5a742c49707e137362218dcc92ef25dc2b5938a9d07031c6e64e699d7247e47894e65969e362624c8e2092ef19444bb8d889caf0bb417381591d8d38ae29a87fe9c33124c70c4e298a32140c6314e1d8b0a092499a4e19824e29b2428c2231c322142708cd3b008d382e20490849c0b0f743fc4dff8e062aa2671cce300da0e640ce4dfb8dbe1c0c0534d858a32140c6c245938466194408985929b5736ac3b64df98ca2143c84087651dc61aec74b4dcd8eca1db477187030e3e12b4053833702f5070600881c09b8f24e409190669b7719442bf91690eca3b8c35d938b0ad616326d7c23325353646428929b033936365b289fd16d9362e0868f349b13194476c4d3581a2031c44d4d118b0a23f267cc2c1088633e267ec2c1014d33e606380a699eb0e5493e4b138b0a2c4a676c03322c533ae2c28e1c99c70e549744cdf822603ec5c04cdd81163f4266dc2351bed1dfe1e0877e99b3093499544a3894616321b0c2511f8a155c22385810b56196c1b04cd7849a4c6a66ac2a9054e06b4921482182722082669cd551aa12c1e5838b948c531ccc3d6862887cb00541f29385037d3346633840e98f342bc633c7651dc629ca4c3c2cf130d310694e822d105518fe31f821e982700dc8e64b0b8a9607ec58545958ad61652604c47f09ea12a4712937a97ff1c0c3908f2a8e1f1df438280a681bb1c3c06e4b7b84a638625a5d36d18312d1e07f82c696830e5c1424b35822a1eca2d6c5570b592c4e12591310882406c2d580f327392c3e08d8f6896171654002833705092c1e9e78c8096030f7404287f895ff0484263436183aa074c0d586070bd50b261b082c891331c14944416782960ff4082902682cb05940b7816b02ce2262056c6031e75029e0568003014d2126084851522550d0683c8eda867b0d0419e88488d631ac472b4afd8806146c1f88f111d8a194a57dd22117752be62a593a495ef1aec82c43d588020f6c1ea921107a5))) (q (q (ReplayFast.packedGroup 6 0x1d411684d116b62f54328811b00ca1bbc712865489a3053405082c904f2134403a8c5308fe07fc2798c530ca23cfc3c984a9019200ac452877d0dbe3402268c14d01420b240ff827900ea00a447386ed1cf613447cb8cbc89a3239c3778e2508fe13cc587427989a207fc31a822f18b20eb40438bf510c609e401583fc89a3280c5ad42c9a1ee082405086a1140a250c75f8075059208444a6878f0bca134457589a5192117964d28cc289a3174c05090f704121a842f28a05029a3afc03a82c90a562bfc4b183c11f7e427c4e0831d09a224ca3c7c26916e1179610490f701421a845028ebf00ea25a42f2878e92d301d45d38bd512d22baa2ffce5112f1179632889791ca244c42ff85e492d33944328897891730b046bc45e5944a0b22276c11b22e62c3a188c52b0cd62b8a0a8c5d70bc903b60a8831101d902860a68afd11722e5c0ff84ed0142112406880c9115e235c10483c114dd02865cb81ff014238f456880d1019222ba050cb9703fe25a48e5807501a208b406480a115a2270a4b4cb9703fe082468c822901a20282276cb9703fe14c46a284f312d6199427680c911d522e657e896901a2031c59c91cb00ea08b412188b89673082487b80d1018e22ba4b4c96902992bfe10490f712d525a6045896895d7152c88349698a622bac43a40a192d222bc4a180a100d2241a49bc15b126d2bf604680d1100a031c0648b9695d713fc2798d4495a308247b08f1e8f1f35e43c78cbc94df472c22a4a2988fe13cc32884a49127042c4494a05844608b48a2901a940708bc9c18bd493a7190c91a49cb8a5604b41d6866b016206943688307860e03524c7c10b233d21368ea8fb08f27110c62941c99d7a014a0a6c14d03922ee49e78ca08e8700f43a145db9d2a39ec38290a50527110431d41c9829a07245f191c5199507260a6829303921e4c2ed4847909a38fa3c9cedf008e08b41218ee51c7a04ac0c7818d132e3a8c0ff8943041a1a4c74e45db83920534149820914063afc023822d0592250c108894d0afe42bc13487651dfa32520e4c9cb029a021c0e48b5f238a2fe20e4c22f108e090402389d303fe00a47aa883f0bb60e4c0e4898f0f25274e8d18b74939b36c447349cb829a0a4c501820912c627346318c290452152c4a1897304c20f048858ea5139527361179221231a2eaa3ebcf95110118a637887ad09210a4e0a6829313a6354a149c14d139a18a45cd8293066b082404591e885272e6c0ff89cf164a472c023822d008e2e6c06887d70192270c4578069041a07241498334939f07fc9064629806e022c4e786290e72056c414813f1a6e2e22501caeb03f62eaa4e9cd3717c527360a689cd18c2364c6a949cd829a27341179374939f34dc5ba49cd983634dc5af49cb845227162a591888e534acc002c7290009151e3b585470ec5233e283865e8faf2e6c06880c910091d3e0688715818e201237fc1c126e5191e13492c28c63022c314c531164a21d22b6c0d90159152611491888a8f18a41bc44918afe09a41ff8881145215b42db44899e5606f213fd29d0f3a1c143918ed884cf02ac0ebd051095505363188da11bbe37840a68c13008e08b465f89a517ad05362bf8da116722cf462a822f240e35ec01c8491008e075c6a3852b022a00bc3d58ea900ce15142a485470c86191c37886e90dda0f3c91a87331c021c142208d0d012602ac05282bd066e0cb40618f13091207cc3a7827f0e2a28a4133814c83af011c9038d7b1efe00e411783950772043c0f980650de206a474a90590a8a0f3c0eb8e6902ba031c467449198aa481c6bd8b3f16761bfc0d5c66b1efe00e41d6890f221614ac248848f0dea1b443e681ab060b479418281d68dff368462a92071af608bc120808d108d18d604389c48c6336846ef87d70dfe18c46bd8e5103f6152c10489728c63377c6ec8047138e315401b867d0c6218d24e3c57f1d5d1bfe6ef86ff18aa271c9038d7a8faf37646d08ddf139600dc37f80470ca208b494e899f0f3a1c1439182431e0635ea37fcddf1b421bfc6bd822903f6091c10489428dff37646d08edf1cee351c6869259197e056c09f87d70f6e1bfc16f49cb9bbe15fc6ec8c55240e35ec4e38eaf008d271e62a8da1007232fc514888103e64bb233ec67d1c123df24e2c241108d270e4a19137117126fe13b80cf04a23dfc4df49c1841243dc4bd49bf8aae405480249bd8d0613f405949b9a296497a059c69514064aa436b90c5016518e667f868b0c720fc24dbce5d111126d601891aa93673efc72e81c293631a3c7138ef2935f475486e46a994de2d3a350c0870d3f082487b883e8d3b1a7c34e86a90d42284a34ec69f139e1a744e549ab80a64112497c11f268903b608f80ec8c670b6c4c28633217d24b6496892f1239217e42f8887065a21622d6c2510b59266e5688ca4931f218c19b8858923f21d4442869d1111228e28588a29233123457e473b9c661cea056c617015918fe1f7863e8e8f124c57f42e1880a0b82143c4950e8d079614381e48e5b096c7da4099892a02622b4c0390e59159e02d85668ac7132c2b444679c6e158a1dcc22b07710abe17882ae88ab00d423342df80b60b7a0efd07f187505860ef81608133026422a488d808e233403a487793a64f7c4f5482580a6209242dc115225521165838d3c8d37) (ReplayFast.packedGroup 6 0x17e664e8bb5203647b407982c719e112465da8c9d007a06746ad82330922367c295812b1ab62ed410490f70a96388c36f884712e613b635d83c112f1124623f8bb51ab608cc01e90f70a96388c69986e7002a0b7a046c0a1092213b4608808d10e113b6248814d09da028498e8b9118fa15869eb90f4892313b40a683f509220284036856109f60c4461a840b08fe1d8c004912916a9158624880a100da0c44276814d0922028403683ad1fb22edc01484fb21ea1d943b18b231c061ecc0798bb7010e327c892917f0ea10c4688583110bf20eb4335812d0a5648d43c4886489db1244050814d186613b46938bb5011a1a840848e99018a1ba470085611ac633c2350c4ed029a02845da8d271866367c41e909889db0284248806d029a0eb42768d9f0cd614ac096910b0622112491a83bb10c913b623f8c3309e643b2248c0a100da05342768491011a1a8460888719ebe2d52350c19d21460fd4450897f021e2e42248c4910d4213b241ec6e91c062cbc64e44ed9866428c0ce8bb51d9e1bb43828e7b0de23a542768115019218ec22092251e3d13b65da8ecf0dda39ec6ad90f70a9621c2248c49109d920a6221883c892306744148c350ca21242414c3f5033a428c41488a1176d13b661990a3033a367c23f84f309d920a6851847f09ea13b23eec1ff12c51f6e1ca810f1ded1e3e3db84d70acd197e5b3814316c910f654a8072887710ec21e80ee84fb25a42b3421da70e3b3a0d5d1c5197102860d5821d04fa02840a6865f09f6273c5ce8ee10eda1c7c5ce80d119ea031c3c391cb041243c4457465f825613ec4e78be70a563b943c7421d84fa0534050821d0cbd1e3e10490f112d5197e27d853101a223ac0648471818e2e7210ec0a104fa05340d584fb082a1dac399821d041243c44b7896b031e406c111828109f610543b38e7b1e2a09a45bb421d89a23b7c27d821d08821e1c27d83f50f1e20f45ef421d882a1d9c73d876b0daa44c44fb8545043a110c5ef421d83fe15ec2388056835706ac050827d043a307469b8b60843b06ac050827d029a13ec8ce821c81d703ac3b241ab814209f40a681ab09f610543b38e7b105106ae050827d0fb605341fa84fb21ea197c3b28767164639ec0d5820921e21f746c341ab83563c5c5f341ab83563d043c347db8fb6028413e814d13060fd420887671cf625524c1cc5d17be471c663495587ea25524b7c20921e220fa4aad17110533c5c5b047db814213ec0a6463599ea329a2e8c22d16150cee2e88d12866b4eac898427d86761f6c13e8635006e02840a68335239a20a41148f0c905300dc8e684fb07ea10443b2876b0d761c84399896f2096022c4aa8739152a056c4144979a2623de4264496f8412256a19ac27d06760cd24adc08b107d0cee31a87db0256406c111827d014205341fa82091d7e13ec20887650ed61d8c35d87210e661eb4701833b03fe412c4aa805b12b614ac3f1818112d31eec26b87b692b725bc5d7495596162da219dcebf0256406c111896b120e0a1429581cb06764a623eec52b12d51f6e050863104fa18d40a680a11d7e0fd410484fb0fb62c54208896b107e1d943b58767031e1aec39087331cf6406c11187dd12aa3a5c5d4495580563e5a3eecc93161632aa3edc47f04123afc87987650ec63b8c35d894320961f743ed90ea92a3152c5b4427d8c6a26b431a8edf0142053427d82431dca134471e818d132e09f4116820d0d26072a4a1d2b30ad63a32499c5670ec52296628852b18951a7e0fd854b188518d6050814d0d3e18d4046878f0e9f1d3c5a848638a062d2a413c4f51bcd1e4e27d865e8d3f028434f814d0c6a2d8c3c7c1ff23ad18d60a6863501411a7e050814d0d3e18d410490df010e20fa235c46b13ad1a7e050814d0d3e1a8629584fb010e21d234fc0a1029a0fd434f84f108221d9c73d878f0d4213c43c783f508221d94771879308fe0fd42218f3514e640d441e80f3169e190c5ab8313075a4ac23c9c3f509e2264c208478f87ea3fc4208469f814205341fa840f0ece39ec31a869f0d433c5c5ae469f89ea11fc3f086558fc64a0231ac3f51e5d124608c8c0884f31b447e086ce814302840a68279092218d459c8d488c6b35245ec81ff09fe033402b86df0dc61c0c38e86351bb6472c67a80748c6b0334015844307a233d46878e770f0d124613c80a1029a2f642488223134a3302248d01b01e6047466082c71a1d09e613c8491011a1a7a2f2c15b104d124605082791bc605342488ddb1afa2f6462b82270a560b2408a80530f0e19ac91a449198ae1dbc6be42798142053413c8c571a922f6406680291bea330213cc0a11bc609e46ed8c57035601d4115811517b20b260ff8db121c909e6050814d20da315a050c2c9014209e465682c9014209e476f8075029a12445ea85e50f3e389408c90d08bcb01d494e8bd489230b2405082791dbe01d450284911bba19ec3288243133d124624884d184863b940c78e3c892328140ff82431dca38f44a1818d0c690c864a889550642256a0d5c983075a14ac97381aa84f309e416480a10bca01d4116849116b626945fa449181420b2413c85e500ea08b4268802f022a019c37887ad09222dc231ac20d0d2517962f284d117b6293c52581aa8bcb2a0462c8a850355134650488e684f30b24050814d04f2)) (q (ReplayFast.packedGroup 6 0x10440e185571f8a26e4220888d1d062e6a0e1cfc923d60fdc20887651dc63f248f5803700e203cc12b81f5162647ac25084090a62070c499c6431d210f860a483e11405143e84d850e919b093408f83a9062606a493d8fed06ce0c64271465f952a197a300c11f075208ec189857906ce180446644e38626047c8a992b9058a0fb41f781ef248a03bc1ecc01f07b100861898585225e237c10f83eb09c6008481e46c984aa19a42df86c906e1233633a85891265143e287876998f22d3a3abcc6722d1143e2048769169a23345b0857f13b62d7c9718085119a2d842bf89db16be4b8c18983f716a242043b6871f0eca1c0c086850f0942102406888750886031c6b78695162e05ec3f480a70fea051c186c30d0ead276e02d90e321e6003c3b18cb11c062d447e99111169e098c4ed48cd87ee23345af840519a23992466c3f709ea11fc87987630eb6161447e8b6321ba1a0c5a784dd0276052446f8b508ed3426c4668b570ed22d845718b56919b426c46649878aa6261a466cb57023223345b086510a0e110c83b9168919b2d5c4668d0316bd2336221811911991ef62df90e1171a2e7c3de8b788ed32d3c28390271c4a1da48734afd8a0e01641fb8181000e44aa571c3f7169e141c8738485020e3cb43b28b631dc616fc2548ac98c86273e2c2934087c30f8487c42c38c2a154c161425b939e096a532c435158d298638c8c94939f00dc9fc905c8387154c2c285a9059e16fc15082910c42070c7df89348f371e6c2c6465d84c6077a2d3c0370b0a3eac20283f11782125431f8021035e26142f5425b84b62b2406785a72136197210dc1af043519769fb8bf10ca2299c2bf850721ce1d9477186bb204e36bc2c6929917d22fb42a28223007206a47a98319040a4d3481792908b4f096c84d93f717f6439c3b2870317e211145f6844302322b8a222c23f0b0a00e42ab87a90b4e0a2c7a9425b88121974042825b2136273c5f58a65063e298422249cf8b160fdc2508409007a273c28790810ec61d9c7018e7b1c2a098c11d887507564a8c15148758a6e171443a49cf894227cc8d890af04c6303c3b2927b141a1c340f480f523791c660668a048cbb0fdc1d4909b27ee439c3b28ee30476110c4e792e30af23a245fc4579823e49d212dcac9019e426c9fb8bfb14ce095428390e704b616143b58bed11fa1b543c281fd17fa18742bd85790a8a15742a185ab0c86197433786ab0bd61a0c5fc84050e3111160628a0508892bae27785250d192b8e0648cfc95932b2484d83f715c62c1c84087650d763b8c76d840927ee2fcc4bb8ca71b8e2b0c6374ae3a79e3e345f94ad180f6456a564c40921362b2458383dd15a2439c7f387671cf62b849dc8c8e95c34efc5834ac988120f745648fc91fce2fcc8d88c2295a34efc65c4ac99f1a313a161d00721f503b60a9849922063b1c80e809b0f9a093424c80ed0586440a54ec1fd1f3129be942905107a128a6086870f2715289677186bb12ed193e2bf848507ee45a40c087650ec60efc1de8ee31dae12a42e7ce5b0c9e173a502d0af20fa4eda2e7c6450b9d11160868444940711fc9e049f782020b1a4edc11f047646024ebc23f0385246e11888a0888b031428790af0eca1d9c3b687031cf61c7c31d8f5d00ae381c0bd84450016010401f820106ee3834562438183e64c42173c91b049216147fd8313043e008c0d681af04ea0e0417382d5071a4b5c33793670b551cd694e82690f461cd47a449cf99a22fa24e1c4fb225527061248e1d13122b841b849b989ea11fc19a49af880a2f024d6cdb91fdd264e11281fb05822ffc140497f822a25fa4c1c54b153925e65919162922f0fe448b807892df03fc0a5809321ba1c4c8204969845608bc3c34955886a130249bc2c1022a028a18dc121063624ce8658ff290e33d2c65548658c521ed2423c3f921e611fc4994729845a0b040fd854b0e5120f64d7900c8f8308ac3e048298a12129a40ec6951ff11efe2848649006208d475983e722e91dfe314914e8dd7061c02946e7822e19243d38ac90dde0f9c9874187848204b424992b9062624bc8a986f90b0e061c32945958b2a1e0232ac6cd0da237cc8f286ea8c63054c08f81a08b2b3a5494e45618a0e20a229fc9b90efe276a27cc14b180d053664e814b19e1023604680a1029a368c27d8bbb27b2328a206d1a71edd0c460a680a1011a368c1fa8c390622466c6964311811a0284036814d081a368c27d8c3907ea0c4440e819c881b02340508da3029a36a427a847f21da30e2046c08d006e1244050814d09f214fc2068c7d01161ce469d8c6a881b14fc2068149006e48c43b6871f239a263c0ce440d89f60fd401b808b081a391c39c876301e61efc0f4453f9a4e327427f8bb50116033472380f3024a390c67844f9892218c4248808d014205346938d9f193a13e429f814900ea14c44fe89368a7f11fc8ac87790afe4f02248c08d014201b40a684910a7e1654350852b006e0fd427d840d0eca1aec37385611e02017424386548dcf04ac80d8223160a48d2350d3cf193d16565db84fb0a5604ac80d8b6b0446016c8b486550eca11f435d8b05098914fe0a680a1011a01b424890f30eca3b8c27a847f1d7e067432885950952088c29f45958d763b8c3288595145117e69fb8c9a892317e412384910486) (q (ReplayFast.packedGroup 6 0x95456a853505ea06ca0d7d1b3062e112422382cd05b641c49c440f59f7e47fc334836c81d316ac9238985200d027e04f80e901ea120c6068bfb18c244647018763067e105207ac23b07ee161447e81af00520bb407a8e1d0ce63d5c2788d8f05eb131426483eb13120f0430a40f58812146407a912a85db4cdc2c288fd0d22111411d83a905da19cc096898106e20c5470e854d0aa619cc4e08e5f098e0b6c84542ed88123a7401483f72256104407987631c060fdc204852f03ea324c6628cc903fa18743418a071c7625c20fac03d134e44e20d7c58511fa11140d781f509ea12420fac673088a0ea4096836f09e2270426241af87c2316c2808c5e81d308ec0fa802901d206bc1768ebd218e460c1c680b7816e057a176ccc71bca0bd46a741af84760ea408f918104c606bc37c89f3157d06be11d811f2302098c4f98cc681d30c4c11d83f7081238642c2933711fa087c011801d035e3eac0108519225603cc53680e905da12720fac23b03ea31745fd93bb230507d611d8e19088a00840fa4491882a1d8c3b38e031cf612445fc901f185112462488bed27722faa248ca950ea107d624883e0813f027c0fa848387ee1bcc02987b2890316fc36341f583ea0cfc22284fb17f230a460581fd007a03240238265812603fc1608db683eb09946068bfb18c2434c88c409f87ee10240fa80850902027c24191351ee9120e2048445164a124c4298a0f1236361469085011a39027e01483f7225644d41fb84110eca2c8c014912b08121114241849310a603cc29a80d10cda1ffc04f88568907120c087868f1a3512062408491092613d44299297183913d67148c1b0a02307a248c86318b512061328c1d17f60bd46304265888a0dba0fac1f504ca0cfc01484fb1a46332a19fc4fb18c109962048265067d0fce2df898724f109962c2849104ca124c1f883f30902103a132c3f7081e1d943b38b231cf609943d94491847e0fdc24881211b6a402401e8f6f0dba380c888807304c604ec7ee80231ee5124627d8ea483eb07d43c38047088a43d43b38e7b224e4f1c6464483995646c46b441f583ea114420a84818eca2c8c59a4451a7b22fea0fac4450b0a07d21f0cbf7184e00f48fa41f583ea124c1f883f306de00a442d436f882a1d9c73d83479ede00f49e38bec83eb0fdc20a87671cf609949e281f484cb04540fad12717ed010e02181f504ca2dac1a38b7f06de2eec2cd8b910a0e0f848b4436f97660dbc5dc80370812033c5e48334868f2ecc1b78bb907ee10248f6822308a22eec1a38b911b8e37e40ce44519766101451d845086df0dbc5dd847f09ea2dac02d8409030245a400787650ec61aec7018fd316fe27f48f68d9104862e821b7c409006e2f240ce8b6b21e61d8c8da91f916fd099602181f516aa0fdc2408bbb138e06741b7848304ca2dfa241d2e3273e2e421b7c3f706de2ee2240cfd91772141c24082b916fd12066818bb288e34b8c5834451819e096a0fac04303ea17e2001c003001642521d6c79b08290e7e1d6865906d9096e01b8b1b049616147108fab01cd07d602181f527ee30fc63e41f580860fdc0fa93f704b6328c1cf8c6b0a0e43841f0c7651dc6409c764439f994610248f68223068e48fc2e4849084b707d412d8ac318d50d1e08e9025042a297a19ac24b0b4d096e20491f883eb426c9fb8bee83ab00e43d48557048a06a432081d48087096c021833503ea2dbc5c185ed00f63b6c1a38bd122d2166c3b28b071dc62b448138bbe868f3f242cd8b06866b07d40678f051db62c1c2048dc7177e0cd46dd8bd0866b3c1458384091b8e3b6c67b87650eda3b8c3a4871f04ae2efc0898a47006e16142228b131f562e942a682c1066a2f4c1cc8aa10c9a0d1c09d83091b5a087a19ac5bf126616a2168ce0307c10996242810515f907d684d8b588087096c02141c38eae2d9207cc2331f01010e287840901f20c7c56882531b8e406c07981f50a0e0fdc0e184110eca3b8c19a850707ee15fc208876b0f5a182c3b6871f0ec6380c3b287031dc60b442cd8a23008507d6129901b01e610245688dc7063e0fdc2c581f50996141c20887651dc60b44132833594e62d92132c4110ece1d7c3b18e030eca3b8c8cc80c708863cd423a88a3249a12b4240848304ca1142168ca7303d107d62048ad11b8e49948f58253203603cc71e83f70942104419a87650aa6155c77184a90c8614c40fa87e10fc622420fac409094214c48f583f70f7a16fc1508e3313463efc348836905aa0b3207cc50f006e128407c8f8d026a41720e1cb77173a166c5c540f98a1e070c07c83f71e0a141c168841103ea1d945b68b77144a2d9a168c119021a2e4a0fad0250afa0fdc20887650ed61d8c3b68ee30e061eb4701871f0c1607d451e8b930f0e010e1fb9199018e110c6b780a702f61b640a382f1073e1d4c02182d104d644420fac3f708221d9435d8ee303ea25dc2388dcc83eb2e743288e9081f307d407c8b6d16ea2d945bb8651020e302207cc1f51f1a47ac1fb84a108221d943b18ee30ac2337c07c8b93204e07a22b0d1eb24ca12842548add0ca200245c98cb1008d07d678291eb07ee10443b28ee30d7612840fa8b9325ee362a0fad1eb03ea25dc2b08be283eb15845cd41c3806e12847e48071026a340c7e491eb006e01c407983f70812) (ReplayFast.packedGroup 6 0x4ec27ac40503be28342298e84800b4f3c63d8c7f058208cc6fb854b03fa0012277cf8d09a613bc1e8cfa901e606c41fb857f215e1d943b5876d0d761c0c3d6871f0c160f4449c93bf0a2a32ac001927d158a104e19b833325310f46857876d0e3e1d9c73d87650e060fdc0798135063e46545588c73019a000c015939b1e2a35bc1e88ac5008200fc1008141082513be85787671cf6138e8ca8719192511ae4f5846b11ad134e9e78c84899308dc0234483858222c200fc01f0046026c4c2856888ef199c2df89ce88eb07f41188fe088e31e1c228c3a909c5101e7df836887c30954339812d1fc90e0633385bf0a5614fa1b0c039040a0d821a3d1a9276d0cfe72c93f508b503ae07590ae83eb147485240ed8a8a15c478f844108ed027e8d393b680e7010c204807301da027c9e781f517e632e47c28c8f07ee42bc450876504622c8c65387b31c3249049ae41f5a79e0e041fb90af11421d9411b8b23194e1ecc74c847100a506de22381de813f312c1fb8cb5036e027c6ea41b7a36227cc4fc88a11ae6098c3b28237164636cc3d9927b104903b60398043019e07d4076833f036e0b3624684051f462afc85783f714ee1d9459187b301e648ac26184f1059906de66383f7156a00a402c8405088a08fc7108c9308fa2c749289101081e07f493c86430eca1dac8bc8cc90daa1e1400785130c3a1cfc35585af036d0cfe021834700e50a7611c8f7f091a1014788851f1d8a29dc151836f245605fc861829c81db07d4067834701da0cfc014840508120fdc891822307c2021420382a39efe00e424684051e220a8c1b74407930a2a6401d909487c31234857876516461ecc07984050a3e48ac1eccec514ed0cfe0678405067e0fdc910919b18f50cfe2bf848d0052147c7628a7724561304096864325fa3aca076d223192603b46c98c8481db101419f80ed215e03ac639436f891a101453b85ef050f114c1ec8286854706a46f890c303a20a8c9d08218868f0d1c0fa429d880a3bec50683ef1d8e077c2298e9309de14941c541f5819e0fdc0fa93cf17ee15fc14e836f17d642bc28a80cd00061d943b386bb0e0639ec3af805703e6132482c858d0446190c01c848d14ce101453b8ef5098e0af40798ac486df0a74202836e82fb147c246840514ee2f042f7922b0982114c096867709ce44cc0ab817d0d6211921b7c51f0afe299c85787650d7629dc852429d97da08760648a0483eb07d45fb8fa317f507d60fa821d053a3e8c60e851508a10a7624684050a3e3b1414e802b07c2114214ec51f007209447e2855706c226fc2c08f9d053e0a74101820503421e540d2421d843a101482a8c1d0a2a0dba10ec02b0a3e123401e840501923dbc9a78e7b02761d9c273841508a6144c10e43e18a3e1234202851301924d3c09d84e708a6087624684051d8a3e8c2f78a77254231920facc5d088a101454483e10a26317c2df91f080e7010c06783f700e607d41c0821d279e32dc555802909f6448c910912b046e323c653919b00a6061c5834317846a08dc6b2421d870207d4204840708ea32e465b8f85191e0874555822304620c5c653447588ea10246eb8f85236235d223ac38109f6032489c4381a79e2fca18bc6731f6507d69e78cb4813f46c42228d7280e7010c067809f062e00a4067807307ee4f3c0fa8ab7215e448c9108765046e325459180470f66466c0298187190d07d620481f5010a07d41c0838da15e1d9459187b301e600a489182230b16102427d80d10192014c40287ff0b8a1b1435e9274870300a485791230eca08dc59191c118fd07d6857876516461ecc3b3875f1cf61dac3d680292246088c3b1922107020ea41fb838d27360324029800900ae3e6c0f984fb0b1610242e2931104c63dec96184d303e90e3654f8fcc870300a4857912324421d943b38223046e32345918e7b154e00e47bf81a90f66014c9cd8f15007607cc0128f5301361f34787831a816f3af48638273016d0d1e0148d22862f102406780730b160fdc24193cf17f213ec1a3838117fa14d4341831687030eac87a87671cf62fac066805703e61024042876b0f5a28145f6824d19b20a8c068838d0d82098c403856f25850d1e5fc857f0b160fdc1d4847521ea1dac3d68bfd0b62098c3b38e7b081217141a383811e29138e11d86f889070fdc06793cf17f22fc427d90f50ece39ec3af848317fa11d45f580cd00ae1244264c545140a2fb42b889df1e3d124687a876d0e3e13ec2bf9189075a0d0c19c8ef6890743d43b5878509f61a0c3258ff488eb14ac1c6d0f50ec64e6c00480c90ece1d7c73d876b0f5a1d9435d84fb0afe299c1b78f15214a110423d84750ade4dda18bc5c5016507d62b78478833f138c1b34073862e00a41c6858b07ee10240cf80731d3a14bc208912b0ec603cc70181f5010a21d20fac3a903e9067e01483f7198a43d427d8767220248848958e7b0446324c01c81a92342467478a8053190a07cc93d81d104e2138a039c317071a00f41d5802907ee102420790b522f22f1488087650ec6098c0f980c1044608d45918e03054a0a8c3d98073010a03cc09d819f0d7a0db47f7848324f621a2241c31319d10e361fb83170e860cfe9da8caa862f4f3c5fb42f584a2155c4df85ad1f7618ca176c02d0be50b3601480c9224a466c64441b38ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc71540e981d2061404b8be3088a06da04bc02f07f213ec87a912b016a1dac0798053022a088c3c2849303ee16146da8a6d0636072c520861d0d061aac32185ab012e1d1a0fbca5d030106de5f18bab13f22b943b282311646011c7f78e19171106160178405091a147c7d18ec5264e0606029811508e103a65b08fa3047e2d7c24084fb16c61874074916881bf024c0a580df0e264372074c6830b0a28743b587630f0a1d6c35590dd0c862d3c2d587470636025e2239070801f10240678003008601cc007808501d20fe40c2802f01d644ac0c0932300a606a48638ebd2342025c0af418587f210140c282390546466c5164185805e12340c084f11d8a29dc26180f322420182075c4fb01d5060601783f9225602d40848235171d03ae0178849173503a60078b51142e286c20480850b160fe402d80d10e9e1454063840f0b8a1ffc3e787630eda1a5428e86c10d8a1ae49408e030e3e2d7c40387f71016135c8cc902921f2263c30f837513a20114472409f9b56103a007c0cf001e0fe42bf818101d6027c0748185033e15fc27d90f5036e1d9411b8978833f06a411c83190242061c1d4927b06260bac0cf41b7835208e418c8f7f0072124c090814f0b161024520934d1dea3d4c2fd82cb0a8a154416b83ad0aca190c91a84c70a560f042e289e6830b296422884c926e903a60748baa81d70fe40758053005e270a075c0eb171106062c58405091a147c14e8f111d8a29dc91584c1025a415c1e7802724424b9409ec237174503a6519802f09f6114489581151745027e0188235016a3acc27889d2802b08d48b3400f819e027c5af857f143a003c0908493029e11445ab84fb22d21d9435d837d16a600e47bf823903520c649a68ef51ea617ec0ae8e8f0a8a4164981864306720d0c9d78894801f027c5af8b4f0296121c50e805b09f600540c085450a96003c5a989171e3e098c0db40e38296121c27d83f900b643d40c091ef0ec5027e28f848d080a28742c5817d14ee0a7491584c116a604b43318b571fa22d8a00ac3f900b6286c50b8b4f16be13ec0a584870afe43d40c087650ed61d8c00a800f00260ef435d870d0daa380c3ad807901c64c0c26e84db04da09ac31585b3089e14e2039cb7316ba01cc5ef8409013e02145ae8b99005e04241a08be10b7e161447e8820813f00bc1fb8445047e16145d4809f204a00845e1920104620b0489583f317c9027e4d68b8680e72d7401783f700e621245cc40738b160fdc52a9221175200e411c81a900e6027c95c92e30752047c4668601062649ec17b90a906ce0614138829107420bec367409f805e2f0c11b912280e72e1c020c6f31fdd002627d8bdc800b0b3c2248604800701cc02180050082000c7bb8b070812002465c8f850a2a033404f8c8e801300dc8318f77160e102483480c51a123e1428a809f19c9000e7bb8b07006e2dec0748ca707ee14540668003223a1d943b6802b02161aec381871f001103a67bb8ae0808332d401e8f8d160e1454206400580e6010c002403f827e40cc83240098146104c0bd4005819e00dc00280091da22dec074813d049e3ea48e480f303ee1114066878715722af463b83f70a2a3c24049841519961d943b587670eda101424687030f5a39ec3af871f07e22b147ae8f1502ee15f415f803b008200fc623814104de16da0fbca99052e322209ec0371da22dec09e807127a603cc0fb80cd0a2a027c6348f091f4632520fbcc7f18f607a401580c90582024c8c393b6827b32240648347192d03a69df803701d24172076c1fd04c903a601b8ed1024a03cc1fc8b7b01da3dfc1278e39027a07dc80a82f51f8a155c14f84bf1cc603a20fbc0c91aa600ac54a9090827b0fe401b8b7b1da210142468e57019200ac4f98501212103b60f4803d01da3e8c09e82c71a3904f60f4803d07f200b40648f6f0126424436f88a90e064dc2076c78701921afc1328d1e801300dc00480ed0a2a331c066841500e21d943b380f30e0639ec9db8c9305263f12076d3bf001300246428fc9198d002601e8009080a3e34592840c801300241278a31088a353a004c0371f1a353c68d807103fa3b540048d111aa10026579825b0269001610083f705e6001401b8b7b06ee093c7d491c901e64efc2bf90af0ed61eb4305876d0e3e1d9c3af8e7b0eca1c0c35d876303621454066800300ae05dc0bd813d1e6231b47ae849100121354076413d98ea011c0fb813d158a0ccc157859086ef4f3c53090af0eca1c0c35d857f16f603340018d3b140a19fc6348ea11429001601b8ed116f615fc002824f239207a485787630ece39ec8938c87257a003c9cd42f384020fdc7c68b2508161d9c73d84d307a2138a100c4cb080a13bc24683f10a1e0804202848d1f5203cc0d8850f07e215f41fb90af0ed61eb4305876d0e3e1d9c73d87650e061aec28a80cd000605dc02b817b06ee0bcc9cd921b158a010401f86db055e1cdc94c85f10b1908062be803716f642bc3b38e7b232a08021bec2331bed08061fb90af0ed61eb4305876d0e3e1d9c3af8e7b0ec6145406680571eba00ec020803f001207f41008c470cfe2a6c2da85b724fa0df41cc91e68a1f101424683f10afa00dc5bd8ed1000a093c8e481e91f5203cc85787650ece1c0c73d802b0192024c78a80a303e60af4775450184c6) (ReplayFast.packedGroup 6 0xafe339800304d23e8c2048277010e0afc1638a1d169e26240fd814b121e179210ec00304ee08240f382691f460b345a98bab174608ac10e42cd800609a47d1840904ee021c15f82c716ae07ec1128281105a20fc41786850e621684108800d00021c8482d8830858f000c27d89b4857f000c75d8b5e843b237487a41e79f460fdc0018b6916ea1e4c5a640b5800609dc0ea80b50812096c026800304ee08741fb80371792079c5b98ba9162a2f745e18269044a092c83591ed02962e1a0f3c03704962c6c079800304ee10248f692650012079a10ec409000609dc01b8bc9036716148128334816b000c13b81d504b60afc0d9821d000602d45b98b5d136a2ea205ac3f704b645c420a8b4d16a202d45af41b384b60afc00181b316e62d745d48009136906ce12d82bf07ee000c12d8507082a1d947719171169a2d7c868811903662d5a15fc00304ee0afc5b98b5d17522c5474d42bf8a0e16148128fa70ed22d7200ec585043e16ac00e913d079d0a8e0d48405135e13a42738f1108a615a214ec00304ee1024202848d0b9220fc045851f07b23e42149ce0b000509be13b81ff041220fa12dc5cd0005087641391eb17b908065b08a1716ba31045ab41f78aba16ea039cb57169e01cc30741b3a1e61d8c70182690f6e0e9435441a78f8e1ea471083871fc505ee09683a925c105de09682550ce649a47608d57169103fe1fc80fe8013141c00440ff87ea2dd205ac2d10ec501ce9ad80ff169d010e27d895c802b2a8c58891191599003e10181a68007000c007801500862edc204809f0006003c00a8043176e10240399085177501ce001800f1742010c5db8015006e2ecc51d8409019e162c42891cd033a00141608073177213ec4e24073880a29dc2e48f910116216200ac003001e10245b5808716aa010c5db801500723dfc03981d5177501ce00184090b161724039881d011901ce00780030b162ecc1fc8a3b00862edc067817d23362e4200ac003001e2dac5aa8ba102ee2ee400a8bbb09f600c41fc8003001e010c5db912b00e602d200ac003001e05dc5dc8031002905de001800f1766010c5db8fa315f505962a28571221903ae8e58f7f1d6e3bac1b783b3059503a601b825f0b0a092c12d8e211f56358431f40e3927a495c26340739e86429a007c003001e01cc9e7840901922814645809f9dca090c8274097880a096c19a40738006010c350400f801e10240018087019e0fdc03993cf15462fbc01480972202088c04f83f70052025c65084fb2256440455180cf21461bac1c64097843a322a039c00f00064f3c5f780731efe42bc3b28b23012e1eca04fcca30aae3f142c08ff6812f326c2028aa3091a033c53b85ef087e014a039cc9b019e322c91082cc808304b4915400f8006010c61a8c9f001e010403981d51b5101ce1fc88a113e64c34851407188ea0672020cc9f23623572007cc350a1a33ca001c0030086003c5e680411eee00dc5bd8b0716de2efc28a916901a21db408580c70e3e35bc0bd8149027e0e4c1cc8bcf17062f4c092851d02c901060218003001e2f340208b0716de40ac5ac4041819e01045e88b5916de01c49208097179d01c62048f85174a2efc1188ae4808301c40208a4708a101061fb8b5900822e0a038c3f716b22efc11b897e801f003c01b80cf0086000c0398b7b1eee01c47bf824f1c723ea48e480f3013e038c14b82f51f8a0b6c3088613145a16fc15084bf09760b2c28a893481c72e745bb8b8b0a2a04fc20a8f071add027e7bb803716f601c412791c91efe11542a280e307ee03a45b6809f170103a62a280e30afe14548b491890eca1db435d871f20f1038e5168b9316ce07a41fb857f081e038c3b28b9b0d7610149818a770c96429428e8b9e80e303a4038803716f600147bb80d1006e08f48e48b7b0a2a031c0bb80eb175a2df47d18d3b175505de3c38b811f463842075c037047a472482e85ed16f60b0446288b1097612f489888c906720cbc46188c1054242dc4e785d281d301c401b8b7b047a41748e480f301d1027e09f809e81d315fc28a80c722d21d943b686bb0e061c7c0bb80e9027e024c5b6937316d103a65be837d170101c601b8b7b1eee2e3c5c980e9173a4f4c0388b6703d203cc8828fa3173503a61198af880e701cc1278a3117323ea40798b7314aa145406384150eda1c7c0bb813f02922e1c5ee8939003f101481280371782161c0d4801f0ad23b0c2eb8453087e4eb422a83c107a501ce7c68b9916e601cc5ef803700e203cc28a80c7082a1db438f8177027e05245c38d0317b901ce5d48b9916e6102428a807322d22f0c3b68dc70e3e2e1c09f885480e708cc4e2400f819e010c0018073001e03ac0748a21036606de01c8f7f04a2155c80a8361200e077416585ab03b2196c58141b381d22d345108b691f462dd427d90f507021d943b58b7916461e1430e86830d1e1ab43558b6d0726190c096825507c203d4934836d0dfa06bc0c2c053126103a607480eb969a364c5b340e996ee2d342bf83f701d22dd427d90f50eca2c8c35d8cdb16d21ebc9e2823700a6067c5b640e99442101414e8a7716d248ac0799362801f033c001804300e6003c074818507f210249c98fa3036600bc075912a836703cc0d99322830b10240428b6116a210247d18b5f0a062d44068874f018e)) (q (ReplayFast.packedGroup 6 0xf6c8a88c1b0eb22d4406886830192236a07cc003150a114403a9235213e190c22381df01f23092076c003080a0324542817d14ee3dfc84f8041184a301c076807486370c2413189d68623187415542f385e63f1c7248d2485e70bcc53e8bf3182a30c429485c1228226fc611817716b230f401e80c903fa0994602909f07824cfa108c52916b2032478c8c4d0422314434184fd0c3a02cc1558c230072169450389dd083218e2155c1fd0a9601545e3857a842314a45ac85c3264a0ec44e583ed187a0aac1398fc30d26479484382390422308c0fe832085573bec15582fb9c961a4a0aac51b080612348df84e502aa1f1422e80410bc2411a17ac48d0a36100c7628bc115ea29dc1f88ac7025a411c2f0845d05ca055444591be85e7000c4228e49189107461a8899b03a10bae2df908685a30ec484392e707390b360898cf8858f05d491480a285631c8434f427d818e1bfa133c4432719096e16084850126099a10ec047021241320e1c7850d5d050622182c1018e28a2097c6670a56130207fd2350ca902d608f934280bb07ac8078fbc808726bc056400387ee000a004c86516e9000e00180091e5e010a004c00904b62d6412d8a430086000c2bf805d179a02d427880ff160e04ac5b7901b044620ac2c88643135213ec5e740ff8a2a02d612d804300ba2f341fb80371486000c20887650d7647345df822d262a151c5b7405d8a0e096c1fb8a450086104405a87650ec62efc3868ebf13fa2e545c180fb00b90026097800904b62d7c5a6800301fe010c87a876b0ec61eb41004009800609dc021858b0812002428982c68013050401b800904b603fc001804308221dac3b187ad239a070c100ce0304f9070e3b286bb04b6010c0018a57008e08b415841418012096c5ba90f50eca1dac35d87210e6600dc12d800304ee010c204809f239a2da42e88b6c8013096c004825b01fe000c13b80430b161024208876b0ec61eb4701814102da070c5ee878f15bd070e0218003016a211c023416d9d7e294a0a0c0430006096c07f84110eca1aec5b9929d1b1a036c0a0412f825e096c0b6848d000628645a68a1d142e101402181c309e214542898b5116c623445ab822d06f2190c53b84c08387010c2bf816d04b604bc5a683f91432287400184110eca1dac35d87ad0c8e08742ae8b531efe0dba0b6c12f04b62d742838b4d0006010c2c58201025e096c5a683f90006010c20a87650ec61c0c70185670e821214000800b169e4b8c78e8b508283096c0e1412f880a010c0978141091a04ac74383f12036190c2be8223274616420a0c12f000609dc204814104b21cbc1218ee509a206a471e91ed02fe18fc1514141825e096c021800304ee3afc0a0850716e60fdc5d48b1504d208a4765414184b6010c001841502821d942a289511dc61aec898844102da08b47468a5105634c542a3416d8a962e8a0a0c0430006050411691888283096c00180430a922e8a097c037080a010c00182770b1610240b6808b1c7a050424687391cae1724121848d07e2391c0978e3d0412001453b8f11042a20fc898904b20ae217a0a0c00304ee10240458e3d04861024021858b000609dc2e4808b1c7a088c12d8209107e2c540fd8507247e2da45178547082901761fb857f00ba0ac4327814103e10876001821d00850b1e2e4808c857f172413742599dbe022c12c429d80563c9c02b429384ee08243ee421d845237da0dfcf8b037d06ae0fc8684816b010c00184110eca3b8c35d8942809b18a44734043816a010c5e8872d008602d45d280b50086013401b8003081209dc1258b1b01e62dbc5e491ed04d22efc5c180931325013602180b5009a1cb45d2404d808602d45ac8e810005010e00180b50356010c149821c8087000c05a8409043a3e141fb804d04ee0a7416385530a9a010c0548e190b960afc53e8c4d180a1bd44878f09160d0afe20788a10eca089c5918fef19c9010e05a821d053a000c13b84091f0a08240ff84a1057e308c61e8c4d044a010a163c29d000610247c2858504ee08240ff84a11fee387411182bf187a3134021c32523c62c1c452840907ba010a14ec00308123e1413b820903fe021c14e826f106e38742e583c120f50afe1fb827722ee228214ed1c507ee09dc5f9917d11410876396821d016a000c0ff829d1ae600b45948cb4853b000c0ff80b5053a4714647429d806e10240018277179200b48bd90af222e329a10ec21d1fce102405a83dc843b000c8e2800307ee02d465a8bf3119e323a0f3c49907e102d600182770812079c10e809f016a000c14e825b17c62ddc13b840904d208242e490f10142253434a86831cba25ea14ec21d03ce000c05a804d04ee0824878829c843b000c05a825b16ee09dc20480870b9209a410e8311109e2f8c34a8683136d08760f3848d080a000c05a825b16c208747bf840904ee021c5bb8a5d009a09a42e4884f06de07bc1f8421d816a096c5d68b771e7a000a0f3c0b504b6079c10e8bdf16ee0fe400182770812090c8f68cd11715087612d80b516ee000c1348bad03ce0fe413b840904121724878883f01163afc7538eca83cf02d412d8b6117be43245918765016a096c8738bde816b02d4149800304ee0754026825b016a000c0f384091f4609dc104821d0152092470c85cb057e2d4c5d58e6f16f9) (ReplayFast.packedGroup 6 0x308c5ac80cd054300b413ecdf5189905be13e851b07b645348a882a10b86058c068831102c6034432580cd005a234c465816f269d192e0b180d116c22d8c2a58a3f018e38cc46a431196a630b4066914684fb09f461190fd16b2313c62880cd005a0c4213ec51b0b86308c87e8b59189e03340168e230a960aac36f86190e061c84829827d18790ac60fd82290561191e21685270b8d18ce20b85628c271704054425184a201ca13ec23304f903d633983ab20be03d4364425186f209441d9856d0a3b3e24066933884a318cc1bc8163010a15b4066851d0aae3f1412893970dfa034430988068a3b0ddc1ff8647049a15b428e906909261582323c37707fe08e4856851d8ada03342d7816301a200ac4028df52122171427a813b0a3a0a8a319c3cf06f218cc1d98e7d0ad918ce1e7837907fe15b401e802d019a40848488df50dbe1b741bb813f09ea1c0c3908e030ac2409470a82630b0a4e9c2d380750a9608cc37f462b80da06745bf8bb909fa25ba179c2f3169d053661b8e7d1851000e001814c8c53000c45c461f800620ca30dc00321ed185e00191608c27000c30d46118006242a305c00325a5181600193008bf3000c92e45f380062b5a2f8c00315a517960018a488ba3000c52545cd8006293a2ddc00315b116de0018b428b6b000c59b4075800601d22d7c003150116b60018a7e8b53000c54145a78006315a2d0c00315d1166e0018aec8adb000c5ad45678006305a2b0c003180d15260018c588a8f000c577453f80062aba28cc00317b114560018d7c8a27000c6e8450f8006377a286c0031a91141e0018da28a07000c6cf45018006314a27dc0031bb513e60018dd889eb000c62a44ef8006351a276c00317ad13a60018da089cf000c69344e38006352a26ec0031a89136e0018c7089a7000c68744c98006339a263c0031a1912ee0018d0a8923000c5c2448180063412238c00319e1113e0018bca8893000c6b8443f8006373a20ac0031b29104e0018b308823000c5ea440f80062f6a206c003172d102e0018bb48813000c52643f9800635ea1fbc0031ab50fd60018ba687e7000c68c43d1800635e21e7c00318490ece0018c32875b000c54243a58006320a1d0c003197d0e760018c90871b000c65e438780062ab21c1c00319650e060018b7086f3000c5fa433580063302076c003198501ee0018c9c80e701ec03980ed183234fc578834281db01cc03d80ed00fa0d841328bcd196a0c869058d9684cb01f42f640ed97ee2d749058c351896020419a407380f601cc13280ed06420c962008fb7006e0f541ed91430c06185c2ef8447017e116c28d836723b6165c4d0853d0442171c8e587cd0ca61a1c32b8125237e39e41c186250d950c8603f832484cb03b46408d6b02a32e549058d2481db2fac5a880ed24163042076cbeb16a23054200803d07fe0f541ed80d1064211342ef80c91ede00ac9a786dd0dc604ec70187771c2a098c46b85c30532307c10c8a6b071646fc60d407380f63bfc03d80ed032a01cc5f78b4d03fe0324200852907b610ac0a88fe70b7a08245fe88ab0c3a38d44b24151880214a41ed842b1b920f545f78b4d03fe03242e3826502a200e48a18447118e116c33288aa82a32fec5f78b4d03fe08245f688ab0a9637b40a8895e84cb299c132432f8d0602ca179c4fd107908467878dc080e70654200852907b610ac10882f3241601cc7f385bd04122d4c5b181fb12ba13f47d18b5e80e709a40ca84010a520f6c215822107aa185c2e38b61065e2d7c1bc8f7f00723d6c2a886f52286243c2238073268e116a1bcc26904122d4c0fd82290a961a144a4895f0076470a197c52908560996110852904ca05fc57a42f3880214a41ed842b07aa185c5aa80c900564d3c09d82f31f4609942e342f3827630dc72c814b1ee63002132c2211dba29dc3599046842337240cacbf301f330c49058b5881db01ec04080ed1b922fca076ca5b04ee033c0408b5905e600f462780810422100c99282f480f7000c0768bd5197a00f46a28c531ede1b7470187411b3e01ec19740ed800603b460b8003190603e4693920b172d03e600183ff15de2e5c01e80c901f200ac7b7934f006a472c12786dd02764724701843d1c2a351c1318845091a13d207cc003172e032401e8d1903fa08f401b800316f6472403a826503d103b6076812b1dca000c7bb90f701f22dc46488f150dbe1b9435d87210e6642140018c9d198217440b6807481f33ddc842800321ee082409585c901f2391c80d822306f200f44d28d5b1b4603247b7854b115e1b7c4b9819509d90de60018bb5174e2f64158c26900661a14140800d05621cc207cc5c912c503b60018a8517ea2a041ff837706fa2d6c01e80c900563dbc84886dd0276380c70a826301f203b46128f7f03be05f462a814b06f103e6001813b1fba3e8c0118c551ee613e2076c003007a0ffc7b786dd1c06385413186df0d7600ac064837d1502315c155861b0a5603e40768c07223231521bec0031866482c5ad43799e76301a1bbc00318910dd631c8a0686cf101424683f086c32cb41108342868f170c90143439f6e0f5401b9143068317542b64335965a0f541ed91a50b86316c3ac8c5f0d062d7430e80c9232227c2197c0031b3e17b46294325880200dc7768e46864310049928c1f07aa))) (q (q (ReplayFast.packedGroup 6 0x93c8e5803501d611541d0815b042e0fec27f870b0286229c231878c845b058c12f8277013e0c9413483ff239614745238297250e2f445c18bbf045a04fc830425f82c6097c8ae832522ba4a1c163425f819e027c12f8fa9024a03cc0b180eb05190afe248803d06624652075c4051f5204947bf91cb08aa42b42a88e5706de37c4075428d84fa1dc483484c684fb124427680c709fe390a12fcfa9024a0f7491e8441089e0f8c24040dd81ba097c0b1828d064a00dc13e8c9b03f62dbc06680570dca4734399915f194d0a3603d83810116421415f427d82c60e741928c8e84bf03740b1827d210a0c9414682ed1cfa00dc12f8163177e092c0688005044a0942176c28d006e097c0b1819d1766033406882c7000a0494449427d82c609f4192828d05da0ac473e8bd085db0a34104803702c603441638739176603340fe88af084e22aa163cbb320d233ba146c037051a47241118d59134a2e92146c32b174909f610481630c3617244ad40dd84fa025c01b921327a62dec1c0839d09b601d40fe80cd1e4a2aa204bc16304ae034413b80372426033c9e98b7b02b2001403a901b01e603743b8802d019a0ffc848813f0b76120404b84c681bb124409f80c700660b040498251058e4dcc19180dc84fb09f401b8e17051a0e040668335006e2dec03a823303fa152c02b8af70dbd0a366b5839c84fb35ac01b8b7b00ea058c11e91c901a200140ac81a7046609460638482834f146483484d282b3132483483f4829b05340ac8501034e0b8462541a7829a056454385010072069c1ea83db228607947ad41a7829a312a0acc14d17ee309c0ac8c351cfa2d720acc14d184e05640a68bf700e6069c62d82ed16b9069e28084030b822d74066803d1c46312c37183db07aa1ddc89f842b089a317c27881958c3a11e20acc14d17ee0564039416f88020f5c9f480192285056661383ff02b2316c0a48b5d019a2a2a0accc5d184e14042018b5d007a033401682ab1896187462f85c30a42485a0a6c07304a205340ac8195034e2d345f78163010603340ff80570dca1e145f98401051a2fe40b7827d17f90a365f9840120a9069e0ca8a6702b217044df419582b2069c88982e1032909f62de8f6a82df13fc0b741a7851a056413e84010c26069a13ecb59005609f2146d11302b3056414681630106199417042f3827646fa177ca7722850a36146815905c310041ed8f5b00720f548a18551086a116c153c2e90aca27d2146c28d02b10a6e17082ee851b09dc1ed8f5b00720f548a180cf03cb1544021415982b209dc0ca4159986207940ac82390352058c7bf8f5b00720f2c067914901a2111c10b8469095e0a341f88a7d1e1d0a3620e841f10d5085e8f28e531de905660b1915123b60a642e182910a36100c5e08ef91caa0e2c56391bf017a0e240ac845d0f8a4e9c2f08bb083cb033c618816305e6079206bc0af01ad079601c8f7f047206a4107914906c60a342938423084a169431c829b040a0a9c0f2834b039a0d342c48217065247dc1b443299eda1a5c19481ca869b08e41f884b1215a12cc1b8434b835200e47bf8f1f0a860764165844709720bdc2f5869715210a9e14d8205035208e401c8a0d1df60aa41bf834b076a0d3c0ec834d07824cf214dc23900723d4c77a82a7055a0f04139835b069627a499e8dc4851b00e414d828d0b4a0a94144828b08610a960d4823900723d4c77a83c108ca02bc811428d84e608e42e1932505120a3477a91e51f850a6e0d482391efe283477d92bf1f7e0fbc14d82a506a60f0426084c306ae19da1a9c0391e3e07647e5835325250a9611c80391ea63bd41e0835309810a6e2e19325054a0a6c85d42a5847200e47bf8ef5054a335c0ae4363807206a48a483ed0832105c6e28efb1f7e0d8c47181e521761a746284363835208e401c8f531dea0f048f2862d08c90bce0b180e58a36100c2468ec500723dfc11c81a90bde29dc57a80991e3e411c072827304e24d340258ef5004a4794811906681cb100c5e0851b091a3b1450680e506ae3b747b68689070a170c9a692d08543149c9b0426f8a36100c24681a917820fc456380bf08ba1f142eb90471eb219dc1b183651de905be1cd861d0d061ab20a6c25100e605bc325814d169a2fb45f781f902c6020c104883717e609bc7d1842317f213fc41c414d82de058c041864b05e603341508659005a19a46fa814c8cd3082428d8f470b7a39f4617806d0a2e20e232ccfa30cad0bce5aa826916a608240fd8b59107e10047d18e210b7a2d7c24982f316c5192e0b1816f0106192c5a680cd17de2fb45a681f901060824896464b8c961964323c40107b6191c217466587b6454232ccc231cfa30c2325cb6116aa0ac45a9416f8c9619940b78659019a17040b183db01a2235a332c16f0cb23e8c20085c102c6031c23b8b5f16c618743418311104638d43488a128cb30a845ac427d819a09f2150c0cd22260a84611416f82de192e5f68b4d019a192c5fc84ff17e6058c1ed902c8c972d340668163169a07f45f9829f8a360f6c8a6915101a20a7c45543118c7223e20b7c31102de058c32580cd07b6034432b87f903fa22ac14f88d68caf03347858c288c972d845a9854b0802058c1ed83d501a2031c325864f8b864852325cb5f16c61d6430e868311f638cc47a431182de) (ReplayFast.packedGroup 6 0x186430e86bb18a24c0c29683b10b864b72077c0ef0b8202045968c2281df110c615805b184610042bf8081165a0f6c1ea85c3234a10b43ac8c2d18524dac27887df0c920fa203ccead12a50086281877f09f50076205877f0a31002e00183ff003a0fcc26e85670062045c005802109ce0224113877f0a1a0924173936880430ffc001801d07e6002c2b384dd088600c411d840d010a034401e80c9219224943f786ed036a477a005c4dd0886159c08b80310b42166c03a8021027208c416086f10dd21bb49c187270e9a380c38284ef14f606147ea80ab018607a4047800b093203bc769830902760d241a280790c9a0e8a0c0c4ed25c6124206fc31f0192110c2d685a900c6158497180b509ea0af43878e7e80c715fc22183ff01ee121438087050e120b7c76b81f10efa0efc1de837b0b9e12aa00ec003003a021c1be82090c36018c0d780df1b7a035206fc5031392104200ec00304ee033c0c081af038207246de801d0391008630f937d00e9007608b8443089e17342c2823f040201d401088fd0922103c2428509094e037c3bc84ed1c0210143ea83f10612125458e801c840308fc2c28443022e226434785450dde16ac93c8e250c863e9420741c987fe104401e80c903fa2a3423a826300ea3fec4d541c1835e07046de93e10a31070690384fa835f0f446de83f48303000c0a683cf088600cc2b6803d019207f402a86df06ee1aec38180f70ac206042d3818504aa00820c2c61f19fa01d20c0c54b20b24e3c9818223046615243218075076215e207fcbb30efe2f42071d2071a8501268a786f10dd21eb470183ff0f7608043db868105e6002200ac2310d1e1bc437687270e0a3e3c4418014804714a48a0401583820c5a001c0230412128403980030302012401e80c924163dbc36f86dd1646380c07f81fd0d1e067400a80d101061fb200ac673040e14a4096924126ca4c1400a805307d6038c87240ff9ab210048898e211abe124c6704049894201cc01180030302082407f81851722020c0fd8049107e2e54416859f08020f6c7109155095e10b20c2c2090a520614096867324824d94982805307d611f40d781fb044e092448041af840e28ec5dc8b7f0296038c3d2418590ba0614853868f0de21ccc0d782691dd106be20083db2226388421584930b7a18aa0c2d0a717662efc13481fb1c5e1a3a07fcba1171e09a429480ff24824d945d580530c1e2df207fc52917461f041c98397175e199c2de80fe83030ffc0c0803d01923dbc54686df04c62c8c0178ecf00c2088c4ea80f31fd1060601783ff02ee481c5dd826903f6089c835828102761cc48508fce82ef2e843bf8bac800700bc10483ff010e186c03180d516523c544c583f7082a1b7c7d18b2309d21a3c00182e700e903561fa840b04d2089c140882d0e620924591868f00e9018e30d82090b9220fa011c0630046128403983ff01aa060401e8e2301921b7c5468b2304c61a3c0bb86131a6210041ed85df1fb905de2e08529010248dc85c8177008e0fac1f688530649060601181810c2617045c982c1172a0f6c1ea840123b6193c5cd8b9f0eb21a0c30e89bb0bf6284a0c0c5c10a52020491b90b914b60fac42980f5979e26f45e940d580c6008c13b80cf094201cc06a840d01a202140fe80c90fda21147258fa308ee1a4427784e30d06202a06ac03101aa00f471180c90dbe2c8c381868f00ea04b412a83a90ce60dc415e836d035e014c05380a30882024c2dd83e081ab113c2e680d5025a19cc1d483e104aa490407a91ff06e20db437e84ed081e06bc341861d0309035601880750462045403386f10dd21e147008fa308ee08fc276840f0d0613f4800861d0d561ab424886430726124c090866d1211018e01181c9094201cc03180d5006209dc06783ff030200f40fe8e230192481c84886dd1a8604ec701829f1d7a10f46a94181945a2e749b180f300a6124c5ca831315ea0f5421d833e81ab00c406a803d1c46481c36f8787226a2c8c88a40d5973a4c8c9b14063810214a40188a5b01aa00f471180c9240e4d3c59986df0276060459180670462018c3c340d5864e04b41d48ec10162035416d82b317a10c9e5e89363022a2efa0e4c277019e128403981c9240e143218bc031126d07260e48075062e481c28985b708a2134c33c850f080a29dc02043178a321734159d36308a2014a0e4c031046204549b18519007a3d8c7114063825a0aca011c4a100e60ffc011802f07e62e3c01e80c9269e3dbc5468d1702761b7c13183db08022c8c2ef8fdd1a3e433403081c91a29008e1ff806314b60fd4017803d01924d3c7b78a8d02761b7c36e82631646380c18b85151f463f741fc802322323dcc2644317a23e08dc03a81c900c1018e1ff844901022e94017803d01923dbc54686df04c62c8c0318d770b823f7411f8cd480c7018c0308223211a0c5a09ec13d17590c966ce81cb0c3a13f44ff4323846e019a176c07301ba0532163c0bf08b50a5e45d88b5064e22ca146c06904a103ae063889281bb03ac06e425f83fe0a72075cee5024a097c0758163045a027c1928f7f2396031c22a854516de07fc02b86df0dca1b8c38186d50e3a15ec31a846d194e31bc015919284bf03ac0b1822d013e0c9464d40eb9efe457411683811f520e0c0b180d1024a136c0668277019e)) (q (ReplayFast.packedGroup 6 0x18c1708c4f07fe016c2bf8c4d187a3c6423f8443019201c2031c0df01021284291840327da46942e183db0cf6313c14784a1047206a45e080ef0e8a04dc31f8fad1e223b14563856900c610d43288443124d018e250874514ea29e40318c0281df054c24c83191c25037e06f82e116b1037e04091a507b62d6200bc003002e0ecc043856d04d207fc0ea85c9109e190441f4017829a005c22284f50ada11fc11c85a70afe16bc1d684a107fe016c22180c9005601c403a83a901be03cc3089153062618041f78587125e0e7a00bc445029a169c1bb856d0472005c2bf83ff00b603bc22180c9005601c403a40ef89420ea4971861101bd01c6328811909561de43be872b0e0a004c0524017935e06a411c84050b5e0eb423e84851e220fc42b0856902a60c642298aeb1d25000e03880170016000c077818503e20bac79e811b041234ac5c8831709e60f6c159411b8236059e1ed816f00bb161499f823f00b9046e01883ff1a822e5401e81fd0a82059c4c580f3023607a409d87c31a610bae0c281f100620ffc5788af31a9a2e640fe8b2b0b0a262c6948d3f152a4cfc173d0731b8106160f882eb240e353a077c071002e002c0a68c0f030a03bc60d8b51005a07f460a840107b6177c7ef83fc830b306c23f8c0f183a0a7c6088c15181e30742a583db16a207f40c28c1f0b8627844b1922f02dd038e6a7877f1a5101c6038800b0806005c00181f105ce0bcc04180e3062e0f6c1ea903708590c5e6928b2b1729038e20180e305f70f6c5968f3908590bce20182eb0b820bcc1ed83d5206e4532179c277019e100c5738177267d0bae9038dbd17390b9e5788af317322cac9038d291a7e353c99f8585163a37020f8cd1b1b7a2e3a0bbcb1d1c4101c60058017029a303c03880ef982239f45a8407196a207f40388c1d0b8203bc60f861d182a0f6c4b18e3b13d503be89f83db182901c60fe854b030a305460f83db0b86227a00bc003001603bc00b817700e23cf40f88b2b20da2eaa156cb2b174901c6001800b01de005c0bb807120da0ab2159c1fd106e25742148962855b36f45dc41f78b7a10ca038cd5d1b4e00c40268b15176e00f41fe8d9704c610041ed85df1fb60924038417782ee053410481f71cfa08246178c3709e60ab4296806d0d0630c41ed83d50eb2259a156c95d07b630c20fbcb5f16aa11fc279826903f60a7c5b082ad0a5a2d8c3418b5907b60f540b7844d03ed0ab65af896b129616f472e8b630d0625c214fc1fb07fe016c114854b1632001c1f24177829a308461484f316a6308c1ed820903fe20dc4ae8429052503f624280f720a2129200bc00b01de082400b80fd02ee0a7c1568e7d0a460ffc01881fd0a82262c079811b020a04ec0ce82b30f8633ba156cf3d0062100c0678a3b1c4211f424c8b1d16fe014c85586ef1c4a2ecc1ed9155227e1104414806c853f05dc6de8403174a0f6c89f8e2122362eba0bbc1771b7a3cf49038bba82ef36f4013cba102ee2e945d6802707b61f5a07ec2090a4603f414f82ad1cfa082407e8523185e30c4159c3db227e0ac64ae850900d90ab6201852316aa09a40fd8b5907b644fc2158b630a1218744b6894b23e60c042c186b712b10a7e1048c2116a607fc61183db227e25742848c2c81fb03f414f8e7d01fa0a7c01e82090a460ffc02d8c2f187215fc2a58c3107b625743ec8e230dbe1aec251429f96aa0ac45b040fd9842482c5a940178412002c001814d162a01340f8829f1cfa033c01e840300b62c346cb901f0b0a38841ed87d90dbe1b748128b1d0e0633cc8aa895f01fa024c00b429f9e7a2eda0f8cd5d16562ea2026cb15009a00c40f8829f044e46e214fd2071b5107c65db877f17bd01366c08d5d009a2ea20d7c61d0d062214862888881df03bc0058003035d01e65e88bd300f22f3a0e4c3ff00b603d45e98bd1179e13c430e857f0c9211fc34187e50e7e1f2c35541af839207c46de80810b8248dc59681af0b820b7c5e7861d0d064cfc11f8e330bba284a0f8c081053e2cb41ed83d50b8646943ac816f0aba189c0f88dbd055a08d42a590590f3a1e8c3ba8e750ae6187415942ad97ce462c5f141f1a30a07c214fc08105d64fb414f82e703e20bcc30e8649110a47cc443429f810214b41d882fb055a088c14f93e70afe152c83a9383179d0bce6de8bac85d7170c14f82df1b7a1efc5e842e79b7a4f845e842df9b7a2f4a159d2df17cd0a7e6de8ba483e336f45d741c9810207242e08b2d246e35cc0f8803d00620ffc0fe898b1ba604ec0a584751a0e237c6d941f1810207242e08b2d1799072604081c9165a0f6c1ea85c3234a1d640b7862703e221b4903861d1bd108065ee918b17c107c66bf918f1b0507266b992071ba907060648a8c835f170404092370a5a0ec417d823f05d5061630e818480f301e49c741858f224e3a077c00b029a06142e080ef01022cb491b8c4d09e606bc22190fd16b2314401681fd0192187402a847b0eee1b8a0d7c0810a5a386c1f688fd088643f45ac8c3d005a07f40648119058237ec02a4185801605340778081030a2cb41ed83d50b8646943ac816f0aba189c0d741b58c3a192434187e707d106be0d7803d036a31848c58c64836b07f40168a9d19521e5a0d7cb6323162d7a0c2d0fd16b2313c78c81fd0a96032402a82ab0dbe) (q (ReplayFast.packedGroup 6 0x3aaa074c0d901d203bc35a813707b6482c5e8414ba53a1944505413782c6036402f80730d6a03f403e915b1c8e0f6c079920b023f2efc94e86510f3e38947788485170503be07480d901de046e75f807481df482c0b180d900be01cc28c929d0f321e7c3ae8e250f761a040778405089d03be32884430232099c25584f108fa12142758153092103a606c80e901de01f407e915b00fa058c02f807304ca067425083611c7a088c6cd80ff8afe19442c8879d0e0a03dc67740fd8a4601f40a98499023a053c88740ef81b23afc06c80ef052a033c0d482431dca134471e91ed02fe18fc151841481df058c06c805f00e603bc07ccf8d01b103be03a84a104120fdc30d85070b92152c32885ff12e503a606c816300be01cc074807d094209941b08bb281d33e3420540df8a9e074c5479250813b16145e081e7013903660b18016817700b415540af807219f2056c02b211102ae4a780e881430f6c0b7409d848a2c7a012c277014100860d6900e803b18240ed40178006005c00e80210049018e8518ece804b00940ea8062813741b45e7406385c200e41e2809900c601b46de832081330b84595806c80c701b46cc8d9b161219e48e78cef030e428a012c025094201c40ea8dbd00d9009601281d50806148c01c85c708560f6c1e2806280db00bc07f40638a46100c2e3842b07b600e45e0806306420554137820d0d19018e29184030b8e10ac1ed8bcd00c602ac78f402583aa100c2918039004a088490b83c4804b100c5e08523007201b40128f5b07961544056807907aa0c82012c06d0352100c291803907fe0f6c1908f7f091a01e476284c309820fc42f78157213e03cc2f18099005200f4730813b1d2602e4012804b03da088c6e5806680f312341ec406d88062f0401c80791eb60f2c2a28551015a0f54036407988060f6c0318f1f0a8a01b65d9888117a1018e5e68a4714ed008600e8017000609dc067802080771bf47198f1e804306a411c844500da00e401082e1229200ec78f83cb0ab2085c06f809d015e11942118dbd039100ee01c81a905c208e422284a10882036419d85d50ad2175c21c80250076018c2a2821701be3f5c03c4063807206a401284a101b20b8411c844501023d6c7a98c45001e076418281f305fa0ea48d0804b00c6037c34880bb051619d40cd869701e641145e94021835208e403684a1010200e4291840327da01c45e085c301de026c39d83a923421a340108f1f1cda0b7c28489a2804302048d281a904720f047a9802103b102d62f084c0815f08140e289ec8157411c0aa80410c5e3db204ec08101fa02d2036c1a90472020401c806d042e02ac170914901be02741e580f9015e27b48b582051de903e6234852901b21a2c10080c90ff102760d4803905c2452411c82170ab2111404083c101f20ea407e820513da1194294842326a2027207ec1a90472020477a92d5058a108c4f6846481f308e410b80df0352452404080b5040a080c0e689ed08ca14a4211867b013a098c77d8a0d257e0aa41f783a7032242dc19e814f1641037e29683b10b8609e47cf40b584723bd4747815d26a61192055c1a90472111404080390a46100c9f691a51782170c1ed80ef05ea026c1d491a11fda1a3404e82631df63ac41f78ac7040a4914275409d87fe07045e6409b9f5a04dc56380b9017e0094887804b063a07b2036c1a90472020401c83ff1eb63d4c78f81d907b63f2c010806304c607045e6852902f5018e0d491a1075208e40408a0d24f60aa41a8816108460682010cfcb05ee181c040852327da05ec2e1828b0896299477d401d802e000c0318087004236f400e4021807200740ea80290042172404d89cb0b4a482c1d7806c81370ffc03a809b04d225a43dc409b8a0e032411b911e803b0754017801c80c7000c2228277019e005c001809b00c6027411c8dbd0afe0ffc02d84ed005e110c08b847f21a245bc3bc877d00ea380439587050752400400980ab09220af405a40c39c1e4c0a04ec277019e36f426581a9047200e40d884090b9a1794227802f0886045c8b7807525c6060406180df05d23b0c1018271013a210c10c843906a2245206fc2f70942032c2028f1f131a3ef414340cb85ee06a48d08405047217541c7856508a60f4c534888e8187024c221857f07fe098c135826d04320c2476b87990e0240ec05280ab0196030c706409b81be146428984fb1efe16dc0be850f005216dc1ff80c90cf24d3c54684d30276098c7b9809b03bd037e07c80df082213e401480c90cf2473c9a784bb046e04ec95c807481bf0ffc06f81a90afe00e401780fd00ea067c09691a100a6058408d803d0dc1046e02984ed092232640a587d081fb08dc8e78555022a08dc017857f081e13b429590111d52274c24840f987fe03e4208803d005203248e78f6f269e08dc36f813b00ea2c8c95c91ac81f33dfc246851f01be1014762817c81bf00e4227841307ba0f2c06484470cba2a32031cdbd0a31005e001801700c6053425080df05c203e206fc0f900e300e41ed83d522863d6c22985590895018e222814d051e037c031807105c2313c126805b0afe313427989f70886301408f80fd0e7631448ff81b481fb020429685c305a101c603183a901be020429193ed234a18c42e183db189e301462884430a12192407e406381be) (ReplayFast.packedGroup 6 0x159410a82e905c603c40af91510532476a02ac13115ea2064486889702b605ac47f405187b6100430a9143017e29dc048401f801e2f449038ba4802f003c28c920707e90046007805f00061114007805f0006004400b800b003e36f40388d3e803f003c02f8003002209dc067800b007e007c6a1403f807210041ed82e12286185453b401f801e017c00182390022005c13b80cf0016039400f802900160ffc06481c1269e350413191831529007e00591cf046e34c2008c00f002e002c008850d003e36f426e401f802e002c06480d1001e017c0428029007a000c1ff82390fde08dc0e0805100ea098c36f9183235d005e007805f0006005c01f84a100e2007a01fc00b1732002c516800f00be000c00b803904ee033c00f840105de0b8200fc00b1729005e005840c8023003c02f8010801f003c22283ff002e007c00780552426095c80d80f30ee2161404b80bb019a142c01f8fc7001603440898125139e190c06141258b7e0a4429b89d7107622fc1c581eb11de16cc474411389920fe48128448817703341e884f9005a4d3c21f813f204a12ea02ac00f088a003c02a814d002e007c1ff85c1051e161411f933f139e190c05d80c38a16033401e8443021a1dec25683930ef21df47018e7b1c2a4cc40de40bb94e2009432b4055801e11141e78017005a0ffc0a6801f019a142c01f8561001e16146fa8377204a13d200fc00f0016007c9098055088a0fca02ac01f001e095c80d80f3242601cc00b803d00160ffc221805500ea371c0f480f70e02380c7008e1506361f5202ac0c9007a05ba00fc00f00231114001400f801e00dc70b801700160044286800f051e069c6e3807500aa02ec28a824f001614340d38dc700ea042c3b8850f0b6e007c28940bb8016143416687070dc6465202ac2ed09f5007632881130a1600b481086df1dc6164c2b584ac8023005c02a800f00160494008801d1b8e01d404ac50b07be099a00ec3ff019a142c7d480f302ae05140d8803f0be6110c15f919504d61b7c3718ee30e061c7425680a7055e1ec2008c00b0022371c03a80cd01dd00460ac83ff019a142c01f810d02ae05140a38443005a17cc2f8857f007a152c0fe80bb1c460afc14e80c30dbe1b941358011012a191436a801d0abe14e2092c017051e002c0bd824f1f5203cc3b881351b8e04942da84f9003e10fa09ac135239641a425d41359f52037409a417b8016005c06880cd05da0f4483484bb047a27f403a8629046622c480182cf0c0e44c202ac00f051e005c039800b0a8e00f4221884500aa093c7d480f31ede1b7c77187031cfe03dc27781e91b8e007a02ac00b007a0fcc064802b0a9607f402a86df0d761c0c98180f70ca203f40f4416f858248b4053415d8f9a3d6a007c01702ba003c0b0c14d0283142c066800b019703440aa400f8016005c0a6814102ba02141d6850b019a0a3c01c84a101a21ffc221810d0a621fec3f48139049a1fe41bb83c1001e032a0aec1410016159c0a684a100e230520abd0331bd503ee7878a26807f03ec01f41418016005c068814d0006142c066814102ab053c46b88eb084a20120a7c60d0846109c3ff414181a20f3c04285a70a96110c40087fb07821fe207ec9fd00e903e6176841081d3100c5e0402588061e2c2fe4017802e009425080e922ba2d64038c07105c103a600b8025001615b420680c70a1603a403a800b081a031c07784450a3103be08684430a1615fc328826714521dec3c083330f410096039814d22ba03742084017802e03bc6b58b53004a17040058b51021a110c2858a1d051e161499f89cf0c8612b43be870519da2d641738b4e804b002c5a880c708862d4c06884a116c200945b185c316c22d4c470854b0baa3e4c47940ef802e002c06883f50ada103406380370a16110c08680e900ea0b340a087050a321c6c3be8585049612b47d582cf24fa0ce412840e9881a371c1e18490804b04342bf86490db21e043be8e950e0a4c4c2c681b9014d005e0a682ed1ad61042005c16301de058c012800b01d2369400b40e9801600940b1800301b301f4794400b81f2009400580d9006a3dc408f8024801703f407c81630016009412580e902da47b403a920b09d22d1c23840fd81f203f401280e90ada13b42058269029e406408e846f0921053e012840b07ea00dc75c8075044a0b0401b85850496186c104893a823f16141228ffe81fb058c03980ef80be005a012c0fd02c6036402f8073004a01f407784a106c22f449058d9a823704a412990b281ff1c1405640fd804a036403e8e3d0446391c0798037195e456c0b1805f00e612841b080ef01fa269407f819c81fb047c5d940ef804a099406c408d8886052a012c0f902c6036402f807301d202340778edf00ea482c13484ed0a3215fc94e87990b921d742d8802481df058c06c805f00e603bc08d8f890dee1aec01e929d0a2a08940d540ef82c6036402f807301d213b428c83f508fe0a7a046c0d901f2058c02f8073094203a427484f30b92023434a86830a5e02ca074c0d901d203bc201807d01fa160c5a2858504962b3c7d64137888603dc82884ac81df03a406c80ef02524f22077c0ef2416036407485d10366113a077c0d901d203bc01e816300be01cc09b93191f9211c209bc0ef01ee1c1c3718f6f01df3f24205408f811e))))) (q (q (q (ReplayFast.packedGroup 6 0x224007800b0092009c02dc01d16b1009e0418026809b031c72740498016003c04480090106009c0228095017213fc0a48d2f00ee1bdc37d80e316461c748cb9013055a155c3aa8f7f202a077410e4045803a003c5d9402788020f6c1ea8615165a10b473585bd0a6601742a9854d0b2e1bd46e0400981120074007800b01060024013814d00da0f6c8a880710099009e004800b01a2003c0418089003a142c01380c70e9e3ce43ff40278806007400782fb00d90026007800b01060114044801d0012053404c8027009a00c4024864717a1002600580d1001e020c00e83ff00b600245b08b5f0afe031c08684430f9e41ba004c01d00ee00245f1404581aa05340078207011200740058083008a024403640d58a1603d40444045803a003c0058b55177628d451c8ba101a242c411a80c7021201143f787e916fe09841b2835f06ba0d5409388090fe61fdc3fa8bb70c920dcc18640898226003c005801d01f609a4044856d01a2031c3f8864103aa186c06a411381f609a4007800b0112172442787152692208c13a40fb801e007420540e3803a2f32061c4030b061614233878b004a4a9a05cc01d148d025600e8bce80ef044428581491a5e1e0c03b86fb0e3a118203bc3ff02922134697406389be168a00fcfb722860f540f282e0803b482c03b801d003e018c03984a1001e002c10383431a4901de00e8063003e003c00580830006305420083db165a0b842168fe71e71018e00e806300ee482c116800f028201c46cb407780c6007400f803d241600dc066800f001601dc28580ca80ef081c1ff8d5d162a00b44c58d97027e02e46794063803a007c0b0401d801e002c00e920b09cd007600f801c80971cd403a401d803a00f625082ec803b482c00e800f0016022c79483b2803b482c00e800f0a06141c1d98259012a067200ed20b001e002c04585030a0e0fdc1d98e3d003a091c03a401f8096007c81f805f000600a4007800b1222081c01f8150803f00f4007800b003e46dc273401f809600a400783ff019a408454690910dbe098c134813b027e2c8c2388ebd003e018c1fb87a90a0d012e81f805f0006003c0ea8029007a003c0058fd701c5005e2019164801f012c00b807704ee033c00780c3088a00fc5e840f187b6193a008c50b01e1003e03b80170186003c008844500962f7c07d8711171503ee00b8445018600e413b80cf01722f42025c0770186012c008850b01eb002c078c0d101cb031c0aa4077802e111406180770a31035e1ed845302b9030e007903f002102de05b93a6817310041ed83d5228618542ef83cd017e10d430180fa8137100430a849d0421025e2e182ba802f003c008903f002d012e00b807704ee033c025809185c200fc1ed83d501d2114c52a815c8097012c5e6800b002e06a401c820501ae01dc2c58277019e00440728bcf018e015627f81548097005c01c8f530ab208e477a80770352162c13b80cf0022002c04880b9017e45240e380e50096015416b827124f60b2a048c0d1047200e47a98217041e024404b84690852279a04bc23900723d4c10b84250549024627080c70fda15bc4034077801e00442bf858b002e00e413b80cf00be002c2e68085047206a422780910822142c7d08eaf10ea124403a80d122a60bdc2c3838f018e025c2eb88050ffe3d4c77a86c100ed02460d4805f010a00e413b80cf0122081406b8097840a080c11c85cd018e3a6440287ef0dd20a2c11b8e01141a3bec03a830f06264eb414d85f881233dfc11c805f010a00e47a98ef5042e01de06880c702121fb43f4880706b215bc7f68fbd10050146321823b2729011e99f8d67139d011608483ff0dd2380c8cc86ef0e3a1bb43828e01006204fc04990831b7e01dc0ba8f8326e6028c022848b04da0bc41854017802e0044007800b00a2011c04885c108020f6c21583d504ee033c02f80bb021200641eb801b22aa48bc6f78923027204cc12a82c326361672048c051002e170402383db23b6059a02ec3db080218541e48581095e3702023c00f002e01440238277019e161499f8a47179a009404d4055801e00445c187111799011e02a84930016005c02880d10b82003c008823f267e444c23b8613139e38842a982cf174a011c5e9863301e9011e023823104a1015600b8051001e004400585c104ee033c02f8585047e4cfc02e911308ee184c4e780211c660424098865b1256392c1058f4d05b20b6c4eb845f20e20a24223881a80a3005c007801100be002c02880550822042406880c7010a41b43f484ed1a0604ca02ac00f0022017c00580d107ea031c04281090fd201540938075046208fc3f74055801e00440848fa304f90146007801100be002c06880c71601007e03a86052229006e1e385d503c237c4877401784ee033c007801100be002c00b801f08020f6c1ea80d10bbe031c00d805500a2042405d801907ae02440618313012d030e10f81ef0431025e099889a8123170c04885170c3a025a05dc3db22860d041e6405188020f6c2ef83d504ee033c32780510122006428b861d07ae025c47b8e330dfa0f2204bc627100e10a4476409197ce481c5d7405587b6034445b8f690279006e068805f021208ec1ed801b0272225a00dc23b044610041ed85df0c2a0f5413b80cf0c9e014400d801907ae01542498f1107e2) (ReplayFast.packedGroup 6 0x15c250814c80af05641ed81dd0802067c0fe807700ae082405380d50b7a020c596405783ba067c0fe815907b610042e08e9f08560204278824f019a015c37286e30daa1ddc075913f01421574085861908f6220c2bb410b821622ac87793491f79042e72688d681d7077412780cd033e07f40ac83db0112076c053861d1c9a236203bc1dd029a05641ed819f03a2152c075810b0112076c9f2861d0c9201dc4f1410b8a9607f40ac83db0802025c96c824f014203342ae80570dca1b542ba40eb83a2067c2a581dd03b208a4016d059005a1e72053c15907b6022417f81da809f07140d1815101a203ac119828c8067180c433400d8582042c019822503f2031413280a703761c1c00686e3009d099606287250e4e1c1c372848884c30e540fc82851bfe1cc212ed1b300e90006000887084b700044a842598002185a12bc0011d69094e000860a84a3000455d424f80022faa121c00116ed08f60008cc6846b0004639422d800214fa10fc001197108760008ca28437000464442198002327a10bc00116d508560008aa284230004636420f800231aa106c00116c9082e0008c6e840b000426d420380022a4a100c00118d107ce0008caa83e300045f941ef80022dba0f6c001191507ae0008b6c83d3000451041e780022da20f2c001153d07860008b6683bf000463e41dd80022d320edc00117f907660008bee83af000463b41d3800233220e8c00117f507360008ca68393000463f41c7800232120e2c001074907060008cb6837f000465041bd8002321a0dcc001074106d60008b748367000466241ad8002332a0d5c0011999069e0008c80834b000465d41a380020e720cfc00117d9066e0008c96830f000463d41858002323a0c0c001192505f60008cce82f700045bc4177800232520bac001071905be0008aa482db000450f416b80022ad20b3c00115650596000838682c300041c1415d80020e020acc00106f1055e0008a6282a3000419a414f80022b02076c00101d9052e0008a9680f7000403d40d38002049c1d2807b018e04243f4928301a6476417c8303102e203c1cd827b01da204c335836a8293142c0638033088629ba0a3c4a10057000401541458002326a0a0c001196904fe2658505065d04f60008c931bfa2fda09cc1fb077104d6000839716820a0c0fd82630f52324a099c00116e503be07783f0823f442493b410d834a40e40d140fd81ba01ca077cac709ca125c69c40e7a036087c073863f062a127a05cc5bd0133161412491e0811f3c3c10d85ea8037047486c8eaa80330f5422983db04ee033c05d801908ae264420086150b8217f400d9154807f10041ed861514ee0d9c01f91db22aa18f48234063a55622241c986d7218a1a92024c58124c100ae1c68049021a00ac49c8ad1017100ae0868049071a018c03a83350ca20e04064802b011e03bc1d2408f82323c1414a84db01320e72031c38d00ea04642218049021a095c7e483a50702034428580c700c63c5431d81f303fa1c0c1ce87730aae433c451816503d615bc4784049871a01ec0868443011e0e94285811f01fa023c1d2803700f62b6c024411f821a0e3404780b9874a031c285844309b629bc0158380811f01ec1c080b909b6047470f8335008a110c08c929d02961e7423f87050742023c05640b9870202e403d40fd866a04cc07e404980ea012408f839c8093142c02441338b2a4e2a086c38d06f2045c221838101920432092c47d0ab6499a089c0631ec9043685e90c881f7089c07cc117059103d60fc827e805b07e40168e7b0e4606fa071d29d072a3bba06bc13914220edc48e40d58b7a14b421540b983fe078a057c44303ae03da04cc44304b5025604093ec81230ad4473407780ee27ba044c6fd1c66455203bc5d31cd9003e7208243001e2654213899e80db12c44e740638a16110c08686df0dc63b8c381871d095a029c19b87b080b745448ed85c1010501160b68074804f146c2468f1b237d007630e88ec801f4304057400b8886043406393550b721b62001ce6700c9000600e800100161034007802700e6017c0018fe707b62e52007c00b001e0074000802700e6017c022404d806a406412e87c70f5206a40e8811e804f002c000801d081a013401384a100962e52026c04d0016000400e840d094201c45ca404d8016000400e8b9d001e2e44134840d1456009c25083ff171e08a45ca80371f6e10041ed80bb0a8a0f4c82c855d0f321d7495b4045808a2e42013c00f0002000c0ea800100160074013804596a221945ce40278016003c0008003004e12840388d24804f159c27388650a19002606b83d48003009c0228009003a000406e804b1799000600580d10012128428580c70096000404a8403009a053c675404d806e0f1405c81768003110c08680c727020004026404b806e3edc1a191430aa617a4225404999ea48a41664045804e002402480dd008a038a024c50b018e002c0688155004d011601b8fb7068601c48a185e71f25009e0048037001e002c66e80fb0012017c00e800f0a3205b402580f880130114004814d09420224005800f003a020c068805b018e01c41048b5303f61fb2004c0090112002c007802701a2020c20180c702121fa48898e21093204ca022c04500120224005800f004e0f6c20183d50106018c21640278012)) (q (ReplayFast.packedGroup 6 0x572056c009091a000483d900b248211040798121013a057410280750052427404980f4813b0024000866720f644fc2de83c10e95002604a8009008502560ba800d005a08f2047c5c3012900260ba800101d2002411e8101227d00260ba816b02ce050400492070301009e24684031d8a3d6421a8652800303f4291800101d2009c16982dd0bb208840a786230d1a4fb434e8183237d009e2918403091a03bc0748ec522262bd4096803f01fe117401382e50d190006000823d01d205ac0b3857f005a04f400481408083024c056400181d2148c2018001247216143c593cb046a08643d4818103f6074c0068043044e00c42c2816b02ce082402081f3049240c404789410cde16ac4a2868d0bee1a62020c00d0086427471681348003098c07e84030a4603a4020816702d602d41f78495000208f491c82190c82041c0c0809d048a06a406f4107801a3aec021400181fa010407485230806098c4ec81330afe00b4021800104320204216810187b60502000c02903a6239c11786f11d661ccc321800105060a041c986a703f21a6c1208180816b03f402081d301d2148c201826307e203bc4ec857d0b0a084c09984eb047a02f40168043005202d4080821911ce08bc3788eb30e66190c14183930d4e1a6a080c5230806020421683db08b902d62298140808303a42918403091a444c1f880ef042602d40b489d9020210d402080fe8203444c48c8403237e05fc2e390b881ff17844aa40b581d209dc1398081019e1a342018523091a3b148898dc915ea01e4013812d016903f60b2817501da147c01a804301fa01d40208079080a058207ec0fd0aaa054207ecfa302c103d607f86ec81cf1924072c509026d03760bd86830369030e0068787023208f2053c02d014d02ae2c5815d04863f9c10485bd042e079c0bd861d03f60e6c42083011069029e0068242806700cc0da84031b12029c0998033036a48dc29180ab017202ac10b817b0a1205ec30e806f03d205b443e8585049200940f385ab044e47cc4cc40ab841a01bc10b81e902da07ac115887d03ce4dfc0fd86f10e6602ac5a0817a8157161401285bd227e1d2c1ed86610185029e0199113036900ce0198049880207ba019c0331c42124c0f4816d20e6126c1f7813300de132c9c18443044612d42d5817b0c7247cc89e86830c3a27ea019c0ab026614a4106804903d6029c10b848703d205b406e85bd01c6199c32a818d10222ef484783eb0065038e33385bd0a5207dc21883eb1b860f0409740dd82f60e5c27e861d07f61a0c35687c90eb613640f7844d07a902ae037804903d6029c10b822b270601ba053c0810b822cb40f74049814e033c055821703d204cc2e0804907c102ae037820d09e60ae2053c0ab01ba029c09940dd8a5239ca053c4cb014e03660f382e103dd029e006876f014d02ae05585bd02f61a0c1f584cb001a029c30e84fd20da04cc2948b490dfa0dd2055c00d014e014c1f583ef099602ac06ac3db03dd02ae217842b01aa063c0cc817b0c723674496409f82c6042469a408b845e2c8c35d806721d203cc849406f801a077202bc5bd1dcd013643c886f08462222025c02922de0732006c0452426092c022800d1c7a01f40f080e500220782006c04d008a0364125901b00ae012c00681a680af00dc0229143009e015a006c24b008a0364045901b006e01bc220800d009607348e68056809701142d184b70095022e01b85851f56253c02281e5030a10042d183db1f6e450c2ef80ab163a039a02bc0d1034e015c0a0406f808a08541038037028a10042d183db1f6e0f548a18437163a177c163404f8942017c07e4045828e00d6002815102ea00d480b8044806b05d4002908502a100160168035000a068c037809f02e900d6016802b005a00140d180351da2011606e81c4800b00b4022807b00de05d40ae8f77038a031401b8b7b00ea0b040d880050b16034402787f280df00b40a34045805a051c022805f00e501161148277005a05740b1808b008a05d40378075006e098439c8204808b00b40ae827703f208a40718044805b00b40b18011003d03ae0f1820a819701fc49c8760813700240a2402d805a00dc657814b0196061c0d3914307aa0f6c7db84350ab2154404d40cb805a27f40168037195e032c6b581de819700b401b8caf0392078407a801e805b007c016808d094203ac03e80cb22b601f42f6819c81d7077c03f87608197007c328857f00fa38f41118591003e041c3288037090a1e7c71284ab0882450c2f68144811b35ac107402d803e128401682030686082a016c02d003e069c0a584a1068500b603e801f02021214250915b011a05bc1a181cc803f017c03980dd005a060401a8167003e0502016cd6b00be06c403980dd005a086205fc4ff0a2e06aa034c517019500b6016827700d2061410481e703fe0a4c41b842912ba09dc10488370802177c2c58037247a38fc1ea8f93017e14f46e080eb120a12dc285818081d705cc0b88957032622aa072c0dd026501a601681fb045209dc104893f12c607ec0b18277106e01a4214890512ba091c0b9817112ae3c8c455402d87b607bc0c282290a9600b202bc50b01c9010e0f8815900ae0f6c7ad855107aa00e48a1815700860b82053c15900ae2c9c0f840a1884e10a44ee4077a3e61bf4823405783e2) (ReplayFast.packedGroup 6 0x2c0ae801d0b86149c1d5823b20a61b34019d1e5080d00be003864302ba00742e1800b036a11fc2438133041a149c91a922703c1001e00e800b036a003c021815d000e0f9c23f84870266083415081eb046e00bc9784007801e010c0038033022e04ca019c15d003a170c007804300b2002c0da85270afe0fec50087e30cd61cf40f58e95046e1642003c15d003a170c007804300b2002c0da816d03d2001c09985270afe0fec9b18a0112521f8c0f384bf27621cf2003c00f0086016400581b509521de401980070da500ce0078e71008500760bd800b036a007409984f70c9211fc00780430032187401987811de612a47a781eb00a618040f0403382f6002c0da801d026613dc324878501ba1aaa00ec00b02ba0074019817b0c3a06d40ae81e102b6197c0f7808901a2031c453401d801605740bd801d01ba06d4007804309fa187402381e10092107431c80c701a204242aa889d024e07aa024c0c701a223b486288ee808f0574019ca5b03dd007600581b502ba00740f08529137900760078043003a049c2aa81ea803b003c04f804280170574005840301aa025a005c00f008605b400081e102ba100c0bd800b0266146c03c904701a2155428b80c703d619c4310801c801705ec000800b03c10066396801903cd00c605090fe8033057401885bd003202640f54031801e010c00c81b103d600c406e8033042e082411381fb049226cc4a3403382f600cc0998031036a13dc06e815d0b8202cc4e7856303de1094596403182f600640f58033026600c40ae80010806078402481110a22170412a8125008d00ce00c81eb006605743098049803207ac03781b1001e085c104808323b900ce019815c8033057400c85bd009a1484024404d803216f402581b500660784087804d02664f8c09c86ef042e3894564887e809b16f4293804983de009e20092168033012402582310362013410b820903f600640bd8217072e003c0b1810f0106009c416404d82f6012c2e0804d036a26c4099803303c204fc2c2806c809b05ec025800103c20e6428b861d009a04cc28d807713fd01369f1864d03861bc2025c00f008500b634184fd1339009e0078043005a012c10b859f004e0784046822300ca04cc28891d10de21ccc3c2927103f6023c34186ad0ae218e4026842713c90196016804b042e166401381e1011a088c03286f10dde1ccc38e927103f621ec1068179011f09145d5408d83c2108420e81b50a0a0232013c033001e2d8c0f08249039604e4013404b82f6100c82a802d009600040f080ab084604cc288804b0002023643091d3103d012e0078001010500b6007802d0096000420180830861012e016800103c2146c007824919c6035a016c17b0066003c06e808300c5009e1228bae803711ac22c8876803300cc0f0400f814e0572004c009001a1284000802b00362c9c00c808303da07f40074019803200aa00dc00d008600a40d390990dda39ec3828f331e890026006800104ee020c0ff8043094200ac0078009034d003e59383db1fd500264399098800300b40138403000212840258043001a01f48ad8e3d0446002410b824303d61ca4328800f03cd0026013804b008601f472380f322b6006c006802d0002023410e820f033a1944004408d804e012c021807d1c8e03cc35a83db22b6006c006800103fe0184720808d04021ca4108408d801219440e6406183c6075a025c027009600cc03081ff0002100c0468e21093203aa046c0270806148c02583db08560884016913f01120f542298615164e0824019806103fe000425085fd079225842ea856521aa3cda030c027009600cc01685230002051459383db03da082489f81fd0561012e02581170001012e046804b005a08740148a0900c102360258001011a08bc07c408d800200b40468117004e148c24c840302a613ac9e586371d8a38c49b1809b03d902360148001005a023415b820e811b009c04683db045e239c3788e9520b215147ad808f0a960802047c09100010236000808d11ce1bb438280f70415023601681448097090c2bf8027005a085c11780010a46012c0a98117088600bc37387a70f5645bc0bd86ed0a8a07ac96587052206096c06090d51c8a35b2025c027005a085c117805303de0f6c03286f11d2a4164020ccfb04b500b601385230806020401680d5085900b60208027010248dc13b84030002012c021834700360234250802d018605f43c3864d01c9012e0208027010248dc2918403000210b41ed804b043d01060138523010248dc201842d07b6087c01384030a46020421683db011e046c0218001075218c4105810501ce0692013c1470001002624280ae8003010402180350002149400480410086123409584c50806480c1f882210d66161c01384e4808300040208009011e02b4468819d013a428c08a90cd0de23a549b1905903da15140748144808302d40a880090002057405688d100ea433437687050de23a5411b8115005208b406785250afe4d8c75481a30c86429491a84410082081205ac0ad00f6002423b8000813b02b4000808f013a0872056c0df015a002400080b511a225a412181eb219a1bc4393898303ce3a5482c81ef0a8a03a61ed8f5a81bf02b4004800111a207fc4e689690f0e045416440b5801200044688075015a054408a822f0592))) (q (q (ReplayFast.packedGroup 6 0xc29580ed0d06009c0ae80c9003e009400c402780220114021814702ea094c08a825c804b14ac096818b032212f403a88bd07160a5a00cc0191225007e00d81a30026004400180450086051c0ba8165045a08c41f0807480373f140084013802601ec0088003008a010c0a38175044608ac03a812d2216172c0e7401380f6004400180450086051c0ba815d00262ef407982c8802706e4022808701da1a0c2e5806280230114021815102ba00a40088a3700f500460a880450086004403a801b002615540764013828e05d4001852b213e08140ae8045008600a408183230dd238040dc848707f615fc92d801301c21bb438282370192028c196916c803701140218075046e051c0ba800302ba00a42208555022a433406480ed0dda14ac3829193040a48d4321916c8023051c0ba804500860544001815d00520ea40088f9b121e19ac885820508fa110412980930192029438093631c02068c3e9824d25e900460a38175000608b42288010803318e436b924e80230114021815101da051c0ba8003025a0ea412980110346093401d85c523fe24b2008c04526c6010a001c14702ea004403d800300ea006405b82048033036c00c4003808a02140e2804303720c7c0878003040a056c0a181311019000e0e280450086043c042815d005206e41fd814702ea124c00d81510afe08dc03386e9018a007c06880590f9e1cac001927f0fd63efc26b880a800704ec05e8003099a1ff200fc1c502ba06e41fd8045008600a4042810f003605442bf80c5046e019c374805901a21f3c395801f0276057c0018391099e202a00fc1c5008a010c087801b02a208dc0ae802900ce007c0dc8085018a1bbc38e831f01a2467c26a84d70ffa202c72c8fbf12e9007e0e2815d008a02147c3401b828e05d40e28045002201ec04281b902ba031406884ff0ffe11dc29a4011808a071402181b902ba004403a822b1e42455a008c01102a2051c0ba8e19003301140e2815d008600a40dc913b040900460e2857f03720114021815d0052453c3749043040a1bbc38e827700221f6c03a4011808a0214021814701a605d2007c5f50c49002e00785c1000e000400881a7019a11dc0e081a5001606ba008c001001e1704008841b082e003433386d723e6005e48f81a4802317041f68001001e034423b8d9d0035003e2e08277000210041ed80cf004e193c068805d0a9a38cc1ea82a71f7221da005c683001638d4188400d87d613041e08dc28003002400280010086003400f804f0479000600280110282003c00280010022071c02f80090806005c11e857f027a0f6c04b8f5b03a638cc30e800b10d9005e0078005002200240b581670b0a009499f400f800a000400881c700be002420180070106003c11e805703a60334034400f800a00440a0816700be00242bf800f0279004600b8011043e444c00440178022002400080172226086a00bc00900be00441ed851b0002016c8a891db0106170c03b8a3f02f900460088277019e0024003801704ee033c01f8008802f481c2bf84030a3612347628001034e061406681091d321bc42ed86ec802300242c5848d0a36001c014805f0002020c00b83db034e0514066808b1ecd002600081c5000e00140ba8035008600240a880cd240e068c2bf808502ca08b48e086f10dda3a5473d87050212034431d8805088207d42e24009800a00d4000808502ea00040688001038a001c0668165045a38142028ffd1f8a41ec0d1825903fa201c71d87ec800b0064002800902ee06e417081c08013001400c8001001200bc0e284a100e2069a004c4a1005600040084005800a010c9038008805f05dc0008186803b07342aa81a48013002400cc005005d002600c8007003a00240e0401d894200ac01982e1000a010c0038031006606fc7d7801c806700240034031894200ac0028043000e1704018801d165a02040048029037a07f48dd403189422c9c015401d801205da00cc007000a010c01481510032087400e819b006206b400084030436425c376875f043e0f6c1ea8097089a05f428480cd032900c6265815105c2087a00ec005003a06b4017d06d0085007610f81510032087420183db012e05f4000821b000e00140218029212e1bbc38e8111003208743d883990f0e0e4c06685111c4a110c0a48925095a075c15e80508033001c0028043003203ec0cd401982a20944250821f001f00e405d83d4800b12840068005001e095c0068005008a391c03f821d000e07fc01b806b0436406c0d88209043e091c7db83db2286030c3c38f93120e0e5429d85c712061b0c490400f801a0014007811d008a01f4003803700320874720819b03f2003403040199c2e0112007c007001e0014006821b0f0e011400380191ad6087200cc0c50225003e002800d0252048c0eb8005001a086c0628045094203dc38380cb0dc63d9410e400783de05741ed804b000e0064121822f0afe1ed43788e950082163a003c007042d002e28b861d0061001e00c8243001606d400384f3026600740ae81ef080203c2003c007005e04cc32881eb047600741d5864302ba170c0078043001600cc29681e102224d8c06c40338d9a00cc368402f805e001c321815d003a170c007804300b2002c0da85270afe0fec3f1873d1d2a011c0f5823720b2265c11c825a808f) (ReplayFast.packedGroup 4 0x239c10f400f801a0024001852900020f6c6e483d505c2001c104800f03da07fc79b400d8012000c2948001036200341ed8dc907aa001c10481fd1e6e003e0c48ded118e123c261400d836212840b180730012000c2948001028a07040fd8227240e087c00680a9039a04541648006801b000c2de81a509fa18740038209019222b2004c0091eee010c0018a5b010214a4000821f001a003c00e81a5025a0ea40d091091029003e04083b10b86003a006c0030102000400883b1264a0fac00640119eee010c0018a5b010214a400e812d07523b040588306801f3f0c36782e505aa0e44425400d800614a40068663001e0eec086400d800614a491a84c10f122b2c23940098006296c04085290002170491c80e300460fb40068d9d0dae005a001c009028e05d40ae81b9008a000c009801b01da1a0c00880870192006427e801f0716047a00fc879101612e438b81970d4500460ae80c90372006c0768683002600440a3817502ca08b40db8581034608fc01089b30dfa09640fe88fb21ae25f200dc14702ea004423b814702ea004433380030a5648d400cc04500f60814049804300a6004c220815d0192097a009c013028e05d40088003008a010c0dc801b034600645a48075046208fc23b89b3005a03b200cc013002208fc0dc814702ea)) (q (ReplayFast.packedGroup 2 0x1c06683db0802017c007864f000602fc0aa400f81061fe2005c001001a001c00480d10192000c250807300be0f6c17087f9030e020c903800b0435003600481a7000e002400080cd01a2000c02a81c0801300240078145001a07fc003400d801a003c0c280090942058c0398145000e3c5436f81d51646) (q (ReplayFast.packedGroup 1 0x6cc0a08071026603240018095008605041ed8181002a07cc90381fd07aa08f478a844d0dc61ddc53580b903a5001e01e80030002003400480d10016) (ReplayFast.packedGroup 0 0x40038003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31313 : (runProg 6 (evenMask 217) (s31313,get4 s31313 0) p31313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h36 h38 h44 h52 h55 h56 h68 h71 h74 h85 h98 h102 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4745 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z1009 52),(R Z5848 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1985 101),Z6920,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z399,(R Z4895 u8 8),Z399,Z399⟩,⟨(R (R Z1224 u8 8) u56 56),Z6070,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2281 37),(R (R Z7073 u35 35) u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3211⟩,⟨⟨(R u10 Z678 10),Z5073,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1427 91),Z6398,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z7350,Z2443,Z2443⟩,Z3412⟩,⟨⟨Z807,Z5431,Z807,Z807⟩,⟨(R u91 Z1584 91),(R Z6768 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2732 101),Z7554,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4764 u8 8) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z5960 u68 68) u71 71),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2047,Z6947,Z2047,Z2047⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u10 Z472 10),Z4924,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1247,(R Z6122 u71 71),Z1247,Z1247⟩,⟨Z2329,(R Z7113 u71 71),Z2329,Z2329⟩,Z3274⟩,⟨⟨Z701,(R Z5152 u36 36),Z701,Z701⟩,⟨Z1501,Z6510,Z1501,Z1501⟩,⟨Z2469,Z7410,Z2469,Z2469⟩,Z3489⟩,⟨⟨Z827,Z5507,Z827,Z827⟩,⟨Z1629,(R Z6794 u68 68),Z1629,Z1629⟩,⟨Z2794,Z7662,Z2794,Z2794⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4796 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1126 85),(R Z5988 u68 68),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2117,Z6986,Z2117,Z2117⟩,Z3155⟩,⟨⟨Z565,Z4979,Z565,Z565⟩,⟨(R u10 Z1324 10),(R Z6166 u71 71),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2376 u102 102),(R Z7149 u71 71),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3307⟩,⟨⟨Z727,Z5320,Z727,Z727⟩,⟨Z1519,Z6618,Z1519,Z1519⟩,⟨(R u121 Z2529 121),(R Z7456 u35 35),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3579⟩,⟨⟨Z908,(R Z5703 u56 56),Z908,Z908⟩,⟨(R u98 Z1752 98),(R Z6831 u68 68),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2901,Z7711,Z2901,Z2901⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4852 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1147,(R Z6029 u71 71),Z1147,Z1147⟩,⟨(R u44 Z2224 44),Z7028,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3195⟩,⟨⟨Z643,(R Z5025 u56 56),Z643,Z643⟩,⟨(R u91 Z1385 91),Z6296,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z7308,Z2415,Z2415⟩,Z3353⟩,⟨⟨(R Z776 u71 71),(R Z5377 u36 36),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1544,(R Z6728 u68 68),Z1544,Z1544⟩,⟨(R u55 (R u52 Z2601 52) 55),Z7509,(R u55 (R u52 Z2601 52) 55),(R u55 (R u52 Z2601 52) 55)⟩,Z3670⟩,⟨⟨Z959,(R (R Z5775 u36 36) u56 56),Z959,Z959⟩,⟨(R u37 Z1880 37),(R Z6873 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2940 121),Z7811,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4657 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4749 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1038 u68 68) u116 116),Z5852,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z2011,Z6926,Z2011,Z2011⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z403 u71 71),(R (R Z4900 u8 8) u56 56),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1233,Z6080,Z1233,Z1233⟩,⟨(R u37 Z2294 37),(R Z7079 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3247⟩,⟨⟨(R u10 Z682 10),Z5089,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1447,(R Z6460 u35 35),Z1447,Z1447⟩,⟨(R u44 Z2447 44),(R Z7367 u35 35),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3420⟩,⟨⟨Z814,Z5441,Z814,Z814⟩,⟨(R u91 Z1591 91),(R Z6774 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7634 u35 35),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4780 u8 8) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R Z5968 u68 68),Z1108,Z1108⟩,⟨Z2057,Z6954,Z2057,Z2057⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z483 10),Z4935,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1251,(R (R Z6134 u35 35) u71 71),Z1251,Z1251⟩,⟨(R Z2353 u38 38),(R Z7120 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3283⟩,⟨⟨Z711,(R Z5174 u56 56),Z711,Z711⟩,⟨Z1505,Z6522,Z1505,Z1505⟩,⟨Z2476,Z7428,Z2476,Z2476⟩,Z3496⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5585,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1646,(R Z6800 u68 68),Z1646,Z1646⟩,⟨(R Z2803 u102 102),Z7675,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4811 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1130 85),(R Z5997 u68 68),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u98 Z2160 98),(R Z7001 u35 35),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3172⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4989,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1355,Z6240,Z1355,Z1355⟩,⟨(R Z2381 u102 102),(R Z7162 u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3312⟩,⟨⟨Z733,(R Z5330 u36 36),Z733,Z733⟩,⟨Z1525,Z6678,Z1525,Z1525⟩,⟨(R u52 Z2552 52),Z7465,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3599⟩,⟨⟨Z920,Z5737,Z920,Z920⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6838 u68 68),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R (R Z2908 u116 116) u119 119),Z7724,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩,Z3887⟩⟩,⟨⟨⟨Z287,(R Z4858 u8 8),Z287,Z287⟩,⟨(R u55 Z1158 55),Z6038,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u44 Z2230 44),(R Z7054 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3199⟩,⟨⟨(R Z665 u69 69),Z5037,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1390 91),Z6317,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2431,Z7314,Z2431,Z2431⟩,Z3372⟩,⟨⟨Z781,(R Z5386 u56 56),Z781,Z781⟩,⟨Z1548,(R (R Z6734 u68 68) u71 71),Z1548,Z1548⟩,⟨(R Z2646 u119 119),Z7516,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3692⟩,⟨⟨(R u91 Z971 91),(R Z5780 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6885 u71 71),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2944 121),Z7841,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4733 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4753 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1070 85),(R Z5869 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6934,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4904,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1237,Z6100,Z1237,Z1237⟩,⟨(R u101 Z2310 101),(R Z7087 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3262 u119 119)⟩,⟨⟨Z686,Z5100,Z686,Z686⟩,⟨Z1476,Z6476,Z1476,Z1476⟩,⟨Z2451,Z7376,Z2451,Z2451⟩,Z3446⟩,⟨⟨Z819,Z5462,Z819,Z819⟩,⟨(R u91 Z1598 91),(R Z6781 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7640,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4786 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z5974 u68 68),Z1112,Z1112⟩,⟨(R Z2061 u102 102),(R Z6973 u35 35),(R Z2061 u102 102),(R Z2061 u102 102)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z544 91),Z4953,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6145 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2358,(R Z7127 u71 71),Z2358,Z2358⟩,Z3291⟩,⟨⟨(R Z718 u74 74),Z5191,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1510,(R Z6572 u35 35),Z1510,Z1510⟩,⟨(R Z2483 u108 108),(R Z7435 u35 35),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3546⟩,⟨⟨Z883,Z5601,Z883,Z883⟩,⟨Z1652,(R Z6818 u68 68),Z1652,Z1652⟩,⟨(R u55 Z2821 55),(R Z7697 u35 35),(R u55 Z2821 55),(R u55 Z2821 55)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4823 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1134,(R Z6005 u68 68),Z1134,Z1134⟩,⟨(R Z2196 u35 35),(R Z7008 u35 35),(R Z2196 u35 35),(R Z2196 u35 35)⟩,Z3178⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R Z5013 u36 36),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u27 Z1377 27),(R Z6260 u35 35),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z7293,Z2392,Z2392⟩,Z3316⟩,⟨⟨Z753,(R Z5348 u56 56),Z753,Z753⟩,⟨Z1532,(R Z6716 u68 68),Z1532,Z1532⟩,⟨(R u98 Z2577 98),Z7478,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3614⟩,⟨⟨Z930,Z5751,Z930,Z930⟩,⟨Z1799,(R (R Z6853 u35 35) u68 68),Z1799,Z1799⟩,⟨(R u121 Z2930 121),(R Z7773 u35 35),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4123⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4878 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1175 85),Z6048,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2239 44),(R Z7060 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3203⟩,⟨⟨(R Z670 u69 69),Z5042,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1395 27),Z6326,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z7335,Z2435,Z2435⟩,Z3378⟩,⟨⟨Z790,Z5402,Z790,Z790⟩,⟨Z1552,(R (R Z6740 u68 68) u71 71),Z1552,Z1552⟩,⟨(R u52 Z2662 52),(R Z7531 u35 35),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3724⟩,⟨⟨Z985,(R Z5787 u36 36),Z985,Z985⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R Z6890 u71 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u57 Z2955 57),(R Z4737 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4758 u8 8) u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5954 u68 68),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2043,Z6940,Z2043,Z2043⟩,Z3052⟩,⟨⟨(R u65 Z447 65),Z4914,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1243,(R Z6112 u71 71),Z1243,Z1243⟩,⟨(R u101 Z2317 101),(R Z7107 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3267⟩,⟨⟨(R u10 Z690 10),Z5140,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u85 Z1487 85),Z6501,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2455,Z7403,Z2455,Z2455⟩,Z3470⟩,⟨⟨Z823,Z5491,Z823,Z823⟩,⟨Z1622,(R Z6787 u68 68),Z1622,Z1622⟩,⟨Z2783,(R Z7655 u35 35),Z2783,Z2783⟩,Z3810⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4792 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1122 85),(R Z5983 u68 68),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2100 121),Z6979,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z554 91),(R Z4962 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6157 u71 71),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2367,(R (R Z7142 u35 35) u71 71),Z2367,Z2367⟩,Z3298⟩,⟨⟨(R Z723 u74 74),Z5297,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1515,Z6609,Z1515,Z1515⟩,⟨Z2511,Z7441,Z2511,Z2511⟩,Z3564⟩,⟨⟨Z901,(R Z5648 u56 56),Z901,Z901⟩,⟨Z1657,(R Z6824 u68 68),Z1657,Z1657⟩,⟨(R (R u55 Z2830 55) u56 56),(R Z7704 u35 35),(R (R u55 Z2830 55) u56 56),(R (R u55 Z2830 55) u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4834 u8 8) u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1138,(R Z6012 u68 68),Z1138,Z1138⟩,⟨(R Z2217 u108 108),Z7015,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3188⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R Z5018 u36 36),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z6264,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2403,Z7299,Z2403,Z2403⟩,Z3339⟩,⟨⟨(R Z771 u71 71),Z5366,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1538,(R (R Z6722 u35 35) u68 68),Z1538,Z1538⟩,⟨(R u98 Z2587 98),(R Z7503 u35 35),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3661⟩,⟨⟨Z934,(R Z5765 u36 36),Z934,Z934⟩,⟨(R Z1817 u97 97),(R Z6860 u68 68),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u121 Z2934 121),Z7803,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4275 u36 36)⟩⟩,⟨⟨⟨Z326,(R Z4888 u8 8),Z326,Z326⟩,⟨Z1203,Z6059,Z1203,Z1203⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7067 u71 71),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3207⟩,⟨⟨Z674,(R Z5053 u56 56),Z674,Z674⟩,⟨(R u91 Z1423 91),Z6354,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,(R Z7344 u35 35),Z2439,Z2439⟩,Z3385⟩,⟨⟨(R Z801 u8 8),(R Z5413 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),(R (R Z6747 u68 68) u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z7540,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,Z3742⟩,⟨⟨Z1001,Z5799,Z1001,Z1001⟩,⟨(R u37 Z1962 37),(R Z6896 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2975 121),(R (R Z4741 u8 8) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4746 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,(R Z5849 u56 56),Z1016,Z1016⟩,⟨(R u101 Z1986 101),Z6921,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z400 u68 68) u71 71),(R Z4897 u8 8),(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6071,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2284 37),(R Z7074 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u55 Z3219 55)⟩,⟨⟨Z679,Z5077,Z679,Z679⟩,⟨(R u91 Z1428 91),Z6450,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,Z7352,Z2444,Z2444⟩,Z3413⟩,⟨⟨Z811,Z5432,Z811,Z811⟩,⟨(R u91 Z1585 91),(R (R Z6770 u35 35) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2734 101),Z7556,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4765 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R Z5965 u68 68),Z1095,Z1095⟩,⟨Z2054,(R Z6950 u35 35),Z2054,Z2054⟩,(R Z3100 u116 116)⟩,⟨⟨(R u10 Z480 10),Z4925,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1248,(R Z6124 u71 71),Z1248,Z1248⟩,⟨Z2332,(R Z7115 u71 71),Z2332,Z2332⟩,Z3276⟩,⟨⟨Z705,(R (R Z5153 u36 36) u56 56),Z705,Z705⟩,⟨Z1502,Z6512,Z1502,Z1502⟩,⟨Z2470,Z7423,Z2470,Z2470⟩,Z3491⟩,⟨⟨Z828,(R Z5545 u36 36),Z828,Z828⟩,⟨Z1631,(R Z6795 u68 68),Z1631,Z1631⟩,⟨Z2797,Z7664,Z2797,Z2797⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4797 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1127 85),(R (R Z5993 u35 35) u68 68),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6987,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z3158⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4980,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1329,Z6234,Z1329,Z1329⟩,⟨(R Z2377 u102 102),(R Z7151 u71 71),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3308⟩,⟨⟨Z728,(R Z5323 u56 56),Z728,Z728⟩,⟨Z1520,Z6620,Z1520,Z1520⟩,⟨(R Z2537 u97 97),(R Z7458 u35 35),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3589⟩,⟨⟨Z909,(R Z5734 u56 56),Z909,Z909⟩,⟨(R u98 Z1753 98),(R Z6833 u68 68),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2905,Z7718,Z2905,Z2905⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4855 u8 8) u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1148,(R Z6030 u71 71),Z1148,Z1148⟩,⟨(R u44 Z2226 44),Z7030,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3196⟩,⟨⟨Z644,Z5026,Z644,Z644⟩,⟨(R u91 Z1387 91),Z6302,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2421,Z7309,Z2421,Z2421⟩,Z3355⟩,⟨⟨Z777,(R (R Z5378 u36 36) u56 56),Z777,Z777⟩,⟨Z1545,(R Z6730 u68 68),Z1545,Z1545⟩,⟨(R (R Z2641 u116 116) u119 119),Z7511,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3689⟩,⟨⟨(R u91 Z964 91),(R Z5776 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1881 37),(R Z6875 u68 68),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2941 121),Z7816,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4659 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4750 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1039 u68 68) u116 116),(R Z5853 u56 56),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6927,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z404 u68 68) u71 71),(R Z4901 u8 8),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1234,Z6082,Z1234,Z1234⟩,⟨(R u37 Z2296 37),(R Z7083 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u10 Z683 10),Z5091,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1469 u21 21),Z6462,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2448 44),Z7371,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3441⟩,⟨⟨Z816,Z5443,Z816,Z816⟩,⟨(R u91 Z1592 91),(R Z6776 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2753,Z7635,Z2753,Z2753⟩,Z3756⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4783 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1109,(R Z5970 u68 68),Z1109,Z1109⟩,⟨(R Z2058 u102 102),Z6956,(R Z2058 u102 102),(R Z2058 u102 102)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z484 10),(R Z4942 u36 36),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1252,(R (R Z6136 u35 35) u71 71),Z1252,Z1252⟩,⟨(R Z2354 u38 38),(R Z7122 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3285 u56 56)⟩,⟨⟨Z712,(R Z5183 u56 56),Z712,Z712⟩,⟨Z1506,Z6524,Z1506,Z1506⟩,⟨Z2477,Z7429,Z2477,Z2477⟩,Z3505⟩,⟨⟨(R u65 Z866 65),Z5587,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1647,(R Z6801 u68 68),Z1647,Z1647⟩,⟨(R Z2804 u102 102),Z7677,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z4815 u8 8),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u85 Z1131 85),(R Z5998 u68 68),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7003 u35 35),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3173⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R Z5002 u36 36),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R Z1356 u74 74),Z6246,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2382,(R Z7164 u71 71),Z2382,Z2382⟩,Z3313⟩,⟨⟨Z739,Z5333,Z739,Z739⟩,⟨Z1527,Z6706,Z1527,Z1527⟩,⟨(R u52 Z2554 52),Z7467,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3602⟩,⟨⟨Z922,(R Z5747 u56 56),Z922,Z922⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6848 u35 35) u68 68),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R Z2910 u116 116) u119 119),Z7726,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩,Z3888⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u55 Z1167 55),Z6040,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u44 Z2233 44),(R Z7056 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3200⟩,⟨⟨(R Z666 u69 69),(R Z5038 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1391 91),Z6318,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2432,Z7317,Z2432,Z2432⟩,Z3373⟩,⟨⟨Z783,(R Z5399 u56 56),Z783,Z783⟩,⟨Z1549,(R (R Z6736 u68 68) u71 71),Z1549,Z1549⟩,⟨(R u52 Z2649 52),Z7517,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3694⟩,⟨⟨(R u91 Z977 91),(R (R Z5783 u36 36) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R Z6886 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2945 121),(R Z4734 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4754 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1072 85),(R Z5870 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6935,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4908,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1238,(R Z6106 u71 71),Z1238,Z1238⟩,⟨(R u101 Z2311 101),(R Z7089 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3263 u119 119)⟩,⟨⟨Z687,Z5101,Z687,Z687⟩,⟨(R u85 Z1481 85),Z6482,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 Z2452 44),Z7385,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3449⟩,⟨⟨Z820,(R (R Z5469 u36 36) u56 56),Z820,Z820⟩,⟨Z1606,(R Z6782 u68 68),Z1606,Z1606⟩,⟨(R Z2778 u38 38),Z7642,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3795⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4787 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1113,(R Z5976 u68 68),Z1113,Z1113⟩,⟨(R Z2063 u102 102),Z6974,(R Z2063 u102 102),(R Z2063 u102 102)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z546 91),Z4954,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6146 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2359,(R (R Z7137 u35 35) u71 71),Z2359,Z2359⟩,Z3292⟩,⟨⟨(R Z719 u74 74),(R Z5204 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1511,(R Z6592 u35 35),Z1511,Z1511⟩,⟨(R Z2484 u108 108),Z7436,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3550⟩,⟨⟨Z892,(R Z5604 u56 56),Z892,Z892⟩,⟨Z1653,(R (R Z6820 u35 35) u68 68),Z1653,Z1653⟩,⟨(R u55 Z2824 55),(R Z7699 u35 35),(R u55 Z2824 55),(R u55 Z2824 55)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4825 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1135,(R Z6006 u68 68),Z1135,Z1135⟩,⟨Z2207,Z7010,Z2207,Z2207⟩,Z3180⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5014 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1378 91),Z6261,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2394,Z7295,Z2394,Z2394⟩,Z3317⟩,⟨⟨Z754,Z5352,Z754,Z754⟩,⟨Z1533,(R Z6717 u68 68),Z1533,Z1533⟩,⟨(R u98 Z2584 98),Z7480,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3616⟩,⟨⟨Z931,(R (R Z5757 u36 36) u56 56),Z931,Z931⟩,⟨(R Z1812 u97 97),(R (R Z6855 u35 35) u68 68),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u121 Z2931 121),(R Z7782 u35 35),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4163⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4879 u8 8) u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1176 85),Z6054,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2242 44),(R Z7062 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3204⟩,⟨⟨Z671,(R Z5043 u56 56),Z671,Z671⟩,⟨(R u27 Z1399 27),Z6328,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2436 44),Z7337,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3380⟩,⟨⟨Z793,(R Z5404 u56 56),Z793,Z793⟩,⟨(R u27 Z1554 27),(R (R Z6742 u68 68) u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z7533 u35 35),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3726⟩,⟨⟨Z989,Z5789,Z989,Z989⟩,⟨Z1958,(R (R Z6892 u35 35) u71 71),Z1958,Z1958⟩,(R u57 Z2956 57),(R Z4738 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4759 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5955 u68 68),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2044,Z6941,Z2044,Z2044⟩,(R u52 (R u44 Z3066 44) 52)⟩,⟨⟨(R u65 Z450 65),(R Z4917 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1244,(R Z6113 u71 71),Z1244,Z1244⟩,⟨(R u101 Z2320 101),(R (R Z7109 u35 35) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3268⟩,⟨⟨Z691,Z5141,Z691,Z691⟩,⟨(R u85 Z1493 85),Z6502,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2463,Z7405,Z2463,Z2463⟩,Z3471⟩,⟨⟨Z824,Z5492,Z824,Z824⟩,⟨Z1626,(R Z6788 u68 68),Z1626,Z1626⟩,⟨Z2784,(R Z7657 u35 35),Z2784,Z2784⟩,Z3811⟩⟩,⟨⟨⟨Z88,(R Z4793 u8 8),Z88,Z88⟩,⟨(R u85 Z1123 85),(R Z5984 u68 68),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u121 Z2102 121),Z6981,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z555 91),Z4964,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6158 u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2368,(R (R Z7144 u35 35) u71 71),Z2368,Z2368⟩,Z3299⟩,⟨⟨Z724,Z5314,Z724,Z724⟩,⟨Z1516,Z6610,Z1516,Z1516⟩,⟨(R u121 Z2516 121),Z7443,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3572⟩,⟨⟨Z904,(R Z5649 u56 56),Z904,Z904⟩,⟨Z1658,(R Z6826 u68 68),Z1658,Z1658⟩,⟨(R (R u55 Z2831 55) u56 56),Z7706,(R (R u55 Z2831 55) u56 56),(R (R u55 Z2831 55) u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4836 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1139,(R Z6018 u68 68),Z1139,Z1139⟩,⟨(R Z2219 u108 108),Z7022,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3192⟩,⟨⟨Z618,(R Z5020 u36 36),Z618,Z618⟩,⟨(R u91 Z1382 91),Z6270,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2404,Z7301,Z2404,Z2404⟩,Z3341⟩,⟨⟨(R Z772 u71 71),(R Z5369 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1539,(R Z6723 u68 68),Z1539,Z1539⟩,⟨(R Z2589 u116 116),Z7504,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3663⟩,⟨⟨Z935,(R (R Z5770 u36 36) u56 56),Z935,Z935⟩,⟨(R u98 Z1845 98),(R Z6862 u68 68),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u121 Z2937 121),Z7805,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4297 u56 56)⟩⟩,⟨⟨⟨Z393,(R (R Z4890 u8 8) u56 56),Z393,Z393⟩,⟨Z1206,(R Z6066 u35 35),Z1206,Z1206⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7068 u71 71),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3208⟩,⟨⟨Z675,Z5055,Z675,Z675⟩,⟨(R u91 Z1424 91),Z6358,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2440 44),Z7345,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3386⟩,⟨⟨(R Z803 u8 8),(R Z5414 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),(R Z6764 u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z7541,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,Z3743⟩,⟨⟨(R u52 Z1002 52),Z5815,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R Z6898 u71 71),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u121 Z2976 121),(R Z4742 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4747 u8 8) u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1026,Z5850,Z1026,Z1026⟩,⟨(R u101 Z1995 101),(R Z6923 u35 35),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z401 u68 68) u71 71),(R (R Z4898 u8 8) u56 56),(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6072,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2285 37),(R Z7076 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3234⟩,⟨⟨Z680,(R Z5078 u36 36),Z680,Z680⟩,⟨(R u91 Z1429 91),Z6452,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R Z7362 u35 35),Z2445,Z2445⟩,Z3415⟩,⟨⟨Z812,Z5436,Z812,Z812⟩,⟨(R u91 Z1586 91),(R Z6771 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7560,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3750⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4766 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1106,(R Z5966 u68 68),Z1106,Z1106⟩,⟨Z2055,Z6951,Z2055,Z2055⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u10 Z481 10),(R Z4933 u56 56),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1249,(R Z6126 u71 71),Z1249,Z1249⟩,⟨(R Z2350 u38 38),(R Z7117 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3277⟩,⟨⟨Z706,(R Z5154 u36 36),Z706,Z706⟩,⟨Z1503,Z6514,Z1503,Z1503⟩,⟨Z2471,(R Z7425 u35 35),Z2471,Z2471⟩,Z3493⟩,⟨⟨Z829,(R Z5546 u36 36),Z829,Z829⟩,⟨Z1635,(R (R Z6797 u35 35) u68 68),Z1635,Z1635⟩,⟨(R Z2800 u102 102),Z7666,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4800 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1128 85),(R (R Z5995 u35 35) u68 68),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u10 Z2136 10),Z6989,(R u10 Z2136 10),(R u10 Z2136 10)⟩,Z3166⟩,⟨⟨(R u10 Z576 10),Z4984,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1344,Z6236,Z1344,Z1344⟩,⟨(R Z2379 u102 102),(R Z7158 u71 71),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3310⟩,⟨⟨Z729,Z5325,Z729,Z729⟩,⟨Z1521,Z6654,Z1521,Z1521⟩,⟨Z2541,Z7462,Z2541,Z2541⟩,Z3591⟩,⟨⟨Z913,Z5735,Z913,Z913⟩,⟨(R u98 Z1754 98),(R Z6834 u68 68),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2906 u116 116) u119 119),Z7720,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4856 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u55 Z1155 55),(R Z6031 u71 71),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u44 Z2227 44),Z7035,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3197⟩,⟨⟨Z647,Z5029,Z647,Z647⟩,⟨(R u91 Z1388 91),Z6306,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2429,(R Z7311 u35 35),Z2429,Z2429⟩,Z3357⟩,⟨⟨Z778,(R Z5379 u36 36),Z778,Z778⟩,⟨Z1546,(R (R Z6732 u68 68) u71 71),Z1546,Z1546⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z7513 u35 35),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3690⟩,⟨⟨(R u91 Z967 91),(R Z5778 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1883 37),(R Z6877 u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2942 121),Z7834,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4711 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4751 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1040 u68 68) u116 116),(R Z5857 u56 56),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6929,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z405 u68 68),(R Z4902 u8 8),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1235,Z6090,Z1235,Z1235⟩,⟨(R u101 Z2304 101),(R Z7084 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u10 Z684 10),(R Z5092 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1470,Z6472,Z1470,Z1470⟩,⟨Z2449,Z7372,Z2449,Z2449⟩,Z3443⟩,⟨⟨Z817,Z5452,Z817,Z817⟩,⟨(R u91 Z1596 91),(R Z6778 u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7637,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4784 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,(R Z5972 u68 68),Z1110,Z1110⟩,⟨(R Z2059 u102 102),Z6958,(R Z2059 u102 102),(R Z2059 u102 102)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z485 10),Z4945,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1253,(R Z6138 u71 71),Z1253,Z1253⟩,⟨(R Z2355 u38 38),(R Z7123 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3289 u56 56)⟩,⟨⟨Z713,(R Z5187 u56 56),Z713,Z713⟩,⟨Z1507,Z6530,Z1507,Z1507⟩,⟨Z2481,Z7431,Z2481,Z2481⟩,Z3539⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5594 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1648,(R Z6803 u68 68),Z1648,Z1648⟩,⟨(R Z2805 u102 102),Z7681,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3824⟩⟩,⟨⟨⟨Z149,(R Z4819 u8 8),Z149,Z149⟩,⟨Z1132,(R Z5999 u68 68),Z1132,Z1132⟩,⟨Z2170,(R Z7004 u35 35),Z2170,Z2170⟩,Z3174⟩,⟨⟨(R u44 Z583 44),Z5005,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1357 u74 74),Z6248,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2383,(R Z7166 u71 71),Z2383,Z2383⟩,Z3314⟩,⟨⟨Z749,(R Z5336 u56 56),Z749,Z749⟩,⟨Z1529,(R (R Z6713 u68 68) u71 71),Z1529,Z1529⟩,⟨(R u98 Z2573 98),Z7474,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3603⟩,⟨⟨Z924,(R Z5748 u56 56),Z924,Z924⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6850 u35 35) u68 68),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2911 u116 116),Z7731,(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z3891⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4865 u8 8) u36 36),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u55 Z1168 55),Z6042,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u44 Z2235 44),(R Z7057 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3201⟩,⟨⟨(R Z668 u69 69),Z5039,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1392 91),Z6319,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2433,Z7332,Z2433,Z2433⟩,Z3375⟩,⟨⟨Z784,Z5400,Z784,Z784⟩,⟨Z1550,(R (R Z6737 u68 68) u71 71),Z1550,Z1550⟩,⟨(R u52 Z2651 52),Z7519,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3696⟩,⟨⟨(R u91 Z979 91),(R (R Z5785 u36 36) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),(R Z6887 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2951 57),(R Z4735 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4755 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1077 85),(R Z5871 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6937 u35 35),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4910,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1240,(R Z6108 u71 71),Z1240,Z1240⟩,⟨(R u101 Z2313 101),(R Z7090 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3264⟩,⟨⟨(R u10 Z688 10),Z5106,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u85 Z1482 85),Z6490,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2453 44),Z7400,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3463⟩,⟨⟨Z821,(R Z5471 u36 36),Z821,Z821⟩,⟨Z1620,(R (R Z6784 u35 35) u68 68),Z1620,Z1620⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7652 u35 35),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4788 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5981 u68 68),Z1114,Z1114⟩,⟨(R u121 Z2093 121),Z6976,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z548 91),Z4955,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6148 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2361,(R (R Z7139 u35 35) u71 71),Z2361,Z2361⟩,Z3294⟩,⟨⟨(R Z720 u74 74),Z5209,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1512,Z6606,Z1512,Z1512⟩,⟨(R Z2486 u108 108),Z7438,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3551⟩,⟨⟨Z894,Z5606,Z894,Z894⟩,⟨Z1655,(R Z6821 u68 68),Z1655,Z1655⟩,⟨(R (R u55 Z2827 55) u56 56),(R Z7700 u35 35),(R (R u55 Z2827 55) u56 56),(R (R u55 Z2827 55) u56 56)⟩,Z3841⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4827 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1136,(R Z6008 u68 68),Z1136,Z1136⟩,⟨Z2209,Z7011,Z2209,Z2209⟩,Z3181⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z5015 u36 36),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z6262,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2395,Z7296,Z2395,Z2395⟩,Z3326⟩,⟨⟨Z757,(R Z5359 u56 56),Z757,Z757⟩,⟨Z1534,(R Z6719 u68 68),Z1534,Z1534⟩,⟨Z2585,Z7482,Z2585,Z2585⟩,Z3619⟩,⟨⟨Z932,(R Z5761 u36 36),Z932,Z932⟩,⟨(R Z1813 u97 97),(R Z6857 u68 68),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u121 Z2932 121),(R Z7784 u35 35),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4187⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4885 u8 8) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1199 u71 71) u119 119),Z6057,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7063 u71 71),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3205⟩,⟨⟨(R u10 Z672 10),Z5046,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1421 91),Z6338,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,Z7340,Z2437,Z2437⟩,Z3382⟩,⟨⟨(R Z798 u8 8),(R Z5408 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),(R (R Z6743 u68 68) u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z7534 u35 35),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3727⟩,⟨⟨(R u52 Z993 52),Z5793,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u37 Z1960 37),(R Z6893 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2973 121),(R Z4739 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4760 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5956 u68 68),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2045,Z6943,Z2045,Z2045⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨(R Z455 u74 74),Z4920,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1245,(R Z6114 u71 71),Z1245,Z1245⟩,⟨(R u101 Z2322 101),(R Z7110 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3270⟩,⟨⟨Z699,(R Z5144 u56 56),Z699,Z699⟩,⟨Z1496,Z6503,Z1496,Z1496⟩,⟨Z2464,Z7406,Z2464,Z2464⟩,Z3472⟩,⟨⟨Z825,Z5493,Z825,Z825⟩,⟨Z1627,(R Z6790 u68 68),Z1627,Z1627⟩,⟨Z2790,(R Z7659 u35 35),Z2790,Z2790⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4794 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1124 85),(R Z5985 u68 68),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2106 121),(R Z6983 u35 35),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z557 91),Z4965,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,(R Z6159 u71 71),Z1307,Z1307⟩,⟨Z2371,(R Z7146 u71 71),Z2371,Z2371⟩,Z3304⟩,⟨⟨Z725,Z5316,Z725,Z725⟩,⟨Z1517,Z6611,Z1517,Z1517⟩,⟨(R u121 Z2519 121),(R Z7453 u35 35),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3574⟩,⟨⟨Z905,(R Z5659 u56 56),Z905,Z905⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6828 u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2899,Z7707,Z2899,Z2899⟩,Z3868⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4838 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1140,(R Z6020 u68 68),Z1140,Z1140⟩,⟨(R Z2220 u108 108),Z7024,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3193⟩,⟨⟨Z639,Z5021,Z639,Z639⟩,⟨(R u91 Z1383 91),Z6282,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2406,Z7304,Z2406,Z2406⟩,Z3351⟩,⟨⟨(R Z774 u71 71),(R Z5375 u36 36),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1540,(R Z6725 u68 68),Z1540,Z1540⟩,⟨Z2594,Z7506,Z2594,Z2594⟩,Z3666⟩,⟨⟨(R u27 Z941 27),(R Z5771 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R Z6869 u68 68),(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u121 Z2938 121),Z7807,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4299 u56 56)⟩⟩,⟨⟨⟨Z394,(R Z4893 u8 8),Z394,Z394⟩,⟨Z1212,(R Z6068 u35 35),Z1212,Z1212⟩,⟨Z2276,(R Z7070 u71 71),Z2276,Z2276⟩,Z3209⟩,⟨⟨(R u10 Z676 10),Z5060,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1425 91),Z6370,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),Z7347,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3388⟩,⟨⟨Z804,Z5416,Z804,Z804⟩,⟨(R u27 Z1571 27),(R Z6765 u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2700,Z7543,Z2700,Z2700⟩,Z3745⟩,⟨⟨(R u52 Z1005 52),Z5820,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1973 37),(R Z6900 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2977 121),(R Z4743 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4748 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1036 u68 68),Z5851,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z2009 u71 71) u119 119),Z6924,(R (R Z2009 u71 71) u119 119),(R (R Z2009 u71 71) u119 119)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z402 u68 68) u71 71),(R (R Z4899 u8 8) u56 56),(R (R Z402 u68 68) u71 71),(R (R Z402 u68 68) u71 71)⟩,⟨Z1232,Z6078,Z1232,Z1232⟩,⟨(R u37 Z2291 37),(R Z7077 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3240⟩,⟨⟨Z681,(R Z5084 u56 56),Z681,Z681⟩,⟨(R u91 Z1430 91),(R Z6458 u35 35),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2446 44),(R Z7364 u35 35),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3417⟩,⟨⟨Z813,(R Z5439 u56 56),Z813,Z813⟩,⟨(R u91 Z1590 91),(R Z6773 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7565,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3752⟩⟩,⟨⟨⟨Z35,(R Z4768 u8 8),Z35,Z35⟩,⟨Z1107,(R Z5967 u68 68),Z1107,Z1107⟩,⟨Z2056,Z6953,Z2056,Z2056⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u10 Z482 10),Z4934,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1250,(R Z6128 u71 71),Z1250,Z1250⟩,⟨(R Z2351 u38 38),(R (R Z7119 u35 35) u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3280⟩,⟨⟨Z707,Z5163,Z707,Z707⟩,⟨Z1504,Z6516,Z1504,Z1504⟩,⟨Z2475,Z7426,Z2475,Z2475⟩,Z3495⟩,⟨⟨(R u65 Z859 65),(R Z5548 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1640,(R Z6798 u68 68),Z1640,Z1640⟩,⟨(R Z2802 u102 102),Z7673,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4809 u8 8) u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1129 85),(R (R Z5996 u35 35) u68 68),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 Z2148 98),Z6991,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3167⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4987 u56 56),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1351,Z6238,Z1351,Z1351⟩,⟨(R Z2380 u102 102),(R Z7160 u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3311⟩,⟨⟨Z732,Z5326,Z732,Z732⟩,⟨Z1523,Z6662,Z1523,Z1523⟩,⟨(R u52 Z2542 52),Z7463,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3596⟩,⟨⟨Z918,Z5736,Z918,Z918⟩,⟨(R u98 Z1758 98),(R Z6836 u68 68),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2907 u116 116) u119 119),Z7722,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩,Z3883⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4857 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u55 Z1157 55),(R Z6032 u71 71),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u44 Z2229 44),(R Z7053 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3198⟩,⟨⟨Z654,Z5033,Z654,Z654⟩,⟨(R u91 Z1389 91),(R Z6316 u35 35),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2430,Z7312,Z2430,Z2430⟩,Z3359⟩,⟨⟨Z780,(R Z5381 u36 36),Z780,Z780⟩,⟨Z1547,(R (R Z6733 u68 68) u71 71),Z1547,Z1547⟩,⟨(R (R Z2645 u116 116) u119 119),Z7514,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3691⟩,⟨⟨(R u91 Z970 91),(R (R Z5779 u36 36) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),(R Z6882 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2943 121),Z7836,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4752 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1041 u68 68) u116 116),(R Z5863 u56 56),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6932,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z406,(R Z4903 u8 8),Z406,Z406⟩,⟨Z1236,Z6098,Z1236,Z1236⟩,⟨(R u101 Z2307 101),(R (R Z7086 u35 35) u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3260⟩,⟨⟨Z685,(R Z5098 u56 56),Z685,Z685⟩,⟨(R u85 Z1475 85),Z6474,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2450,Z7374,Z2450,Z2450⟩,Z3445⟩,⟨⟨Z818,Z5457,Z818,Z818⟩,⟨(R u91 Z1597 91),(R Z6779 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7638,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3767⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4785 u8 8),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1111,(R Z5973 u68 68),Z1111,Z1111⟩,⟨(R Z2060 u102 102),Z6971,(R Z2060 u102 102),(R Z2060 u102 102)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z541 91),(R Z4948 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6140 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,(R Z7125 u71 71),Z2356,Z2356⟩,(R Z3290 u56 56)⟩,⟨⟨Z717,(R Z5189 u56 56),Z717,Z717⟩,⟨Z1509,Z6532,Z1509,Z1509⟩,⟨(R Z2482 u108 108),Z7433,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3545⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5596,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1649,(R Z6805 u68 68),Z1649,Z1649⟩,⟨(R u55 Z2817 55),Z7686,(R u55 Z2817 55),(R u55 Z2817 55)⟩,Z3825⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4822 u8 8) u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1133,(R Z6000 u68 68),Z1133,Z1133⟩,⟨(R u44 Z2177 44),(R Z7006 u35 35),(R u44 Z2177 44),(R u44 Z2177 44)⟩,Z3175⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z5008 u56 56),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1358 u74 74),(R Z6258 u35 35),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2385,(R Z7171 u71 71),Z2385,Z2385⟩,Z3315⟩,⟨⟨Z751,Z5341,Z751,Z751⟩,⟨Z1530,(R Z6715 u68 68),Z1530,Z1530⟩,⟨Z2574,Z7476,Z2574,Z2574⟩,Z3613⟩,⟨⟨Z929,(R Z5749 u56 56),Z929,Z929⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6851 u35 35) u68 68),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u57 Z2929 57),(R Z7770 u35 35),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3975 u8 8)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z4867 u8 8) u36 36),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1169 u21 21),Z6046,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 Z2236 44),(R (R Z7059 u35 35) u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3202⟩,⟨⟨(R Z669 u69 69),Z5041,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1393 91),Z6320,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,(R Z7334 u35 35),Z2434,Z2434⟩,Z3376⟩,⟨⟨Z787,Z5401,Z787,Z787⟩,⟨Z1551,(R (R (R Z6739 u35 35) u68 68) u71 71),Z1551,Z1551⟩,⟨(R u52 Z2656 52),Z7521,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3718⟩,⟨⟨(R u91 Z980 91),(R Z5786 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R Z6889 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57),(R Z4736 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4757 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1083 85),(R Z5953 u68 68),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2042,Z6938,Z2042,Z2042⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z443 65),(R Z4911 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1241,(R Z6110 u71 71),Z1241,Z1241⟩,⟨(R u101 Z2316 101),(R Z7092 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3265⟩,⟨⟨(R u10 Z689 10),(R Z5138 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1483,Z6492,Z1483,Z1483⟩,⟨(R u44 Z2454 44),(R Z7402 u35 35),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3469⟩,⟨⟨Z822,(R Z5490 u56 56),Z822,Z822⟩,⟨Z1621,(R Z6785 u68 68),Z1621,Z1621⟩,⟨Z2780,(R Z7654 u35 35),Z2780,Z2780⟩,Z3800⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4789 u8 8) u36 36),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1115,(R Z5982 u68 68),Z1115,Z1115⟩,⟨(R u121 Z2096 121),Z6977,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z550 91),(R Z4956 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6152 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2362,(R (R Z7140 u35 35) u71 71),Z2362,Z2362⟩,Z3295⟩,⟨⟨(R Z722 u74 74),(R Z5294 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1513,Z6608,Z1513,Z1513⟩,⟨(R Z2487 u108 108),Z7439,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3563⟩,⟨⟨Z896,Z5636,Z896,Z896⟩,⟨Z1656,(R Z6823 u68 68),Z1656,Z1656⟩,⟨(R (R u55 Z2829 55) u56 56),(R Z7702 u35 35),(R (R u55 Z2829 55) u56 56),(R (R u55 Z2829 55) u56 56)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4831 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1137,(R Z6009 u68 68),Z1137,Z1137⟩,⟨Z2214,Z7013,Z2214,Z2214⟩,Z3187⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z5017 u36 36) u56 56),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1380 91),Z6263,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2398,(R Z7298 u35 35),Z2398,Z2398⟩,Z3331⟩,⟨⟨Z760,(R Z5363 u36 36),Z760,Z760⟩,⟨Z1536,(R Z6720 u68 68),Z1536,Z1536⟩,⟨(R u98 Z2586 98),Z7501,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3620⟩,⟨⟨Z933,(R (R Z5764 u36 36) u56 56),Z933,Z933⟩,⟨(R Z1814 u97 97),(R Z6858 u68 68),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u121 Z2933 121),(R Z7788 u35 35),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4239 u56 56)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4886 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1201,Z6058,Z1201,Z1201⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z7065 u71 71),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3206⟩,⟨⟨Z673,(R Z5051 u56 56),Z673,Z673⟩,⟨(R u91 Z1422 91),Z6340,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z7342,Z2438,Z2438⟩,Z3384⟩,⟨⟨(R Z799 u8 8),(R Z5412 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),(R (R Z6745 u68 68) u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R Z2671 u36 36) 52),(R Z7536 u35 35),(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3729⟩,⟨⟨(R u52 Z999 52),(R Z5798 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u55 (R u37 Z1961 37) 55),(R Z6895 u71 71),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u121 Z2974 121),(R Z4740 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4761 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5958 u68 68) u71 71),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2046,Z6945,Z2046,Z2046⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨(R u10 Z471 10),Z4922,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1246,(R Z6116 u71 71),Z1246,Z1246⟩,⟨Z2325,(R Z7112 u71 71),Z2325,Z2325⟩,Z3271⟩,⟨⟨Z700,Z5145,Z700,Z700⟩,⟨Z1500,Z6504,Z1500,Z1500⟩,⟨Z2465,Z7408,Z2465,Z2465⟩,Z3475⟩,⟨⟨Z826,(R Z5504 u56 56),Z826,Z826⟩,⟨Z1628,(R Z6792 u68 68),Z1628,Z1628⟩,⟨Z2792,Z7661,Z2792,Z2792⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4795 u8 8) u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1125 85),(R Z5986 u68 68),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2112 u97 97),Z6984,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z558 91),Z4972,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u10 Z1319 10),(R Z6160 u71 71),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2374,(R Z7147 u71 71),Z2374,Z2374⟩,Z3306⟩,⟨⟨Z726,(R Z5317 u36 36),Z726,Z726⟩,⟨Z1518,Z6612,Z1518,Z1518⟩,⟨(R u121 Z2525 121),(R Z7455 u35 35),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3575⟩,⟨⟨Z906,Z5661,Z906,Z906⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6830 u35 35) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2900,Z7709,Z2900,Z2900⟩,Z3874⟩⟩,⟨⟨⟨Z247,(R (R Z4845 u8 8) u56 56),Z247,Z247⟩,⟨Z1141,(R Z6026 u68 68),Z1141,Z1141⟩,⟨(R Z2221 u108 108),Z7026,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3194⟩,⟨⟨Z640,Z5022,Z640,Z640⟩,⟨(R u91 Z1384 91),Z6294,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2409,Z7306,Z2409,Z2409⟩,Z3352⟩,⟨⟨(R Z775 u71 71),(R Z5376 u36 36),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1543,(R Z6726 u68 68),Z1543,Z1543⟩,⟨(R u55 (R u52 Z2595 52) 55),Z7507,(R u55 (R u52 Z2595 52) 55),(R u55 (R u52 Z2595 52) 55)⟩,Z3668⟩,⟨⟨(R u27 Z945 27),(R Z5774 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z6871 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2939 121),Z7809,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4587 u36 36)⟩⟩,⟨⟨⟨Z395,(R (R Z4894 u8 8) u56 56),Z395,Z395⟩,⟨(R Z1223 u56 56),Z6069,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z2278 37),(R Z7071 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3210⟩,⟨⟨(R u10 Z677 10),(R Z5063 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1426 91),Z6390,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2442 44),Z7348,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3390⟩,⟨⟨Z805,(R Z5421 u36 36),Z805,Z805⟩,⟨(R u91 Z1580 91),(R Z6767 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u55 (R u37 Z2703 37) 55),Z7552,(R u55 (R u37 Z2703 37) 55),(R u55 (R u37 Z2703 37) 55)⟩,Z3746⟩,⟨⟨(R u52 Z1008 52),(R Z5847 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6917,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u121 Z2978 121),(R Z4744 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31313 ok31313)
