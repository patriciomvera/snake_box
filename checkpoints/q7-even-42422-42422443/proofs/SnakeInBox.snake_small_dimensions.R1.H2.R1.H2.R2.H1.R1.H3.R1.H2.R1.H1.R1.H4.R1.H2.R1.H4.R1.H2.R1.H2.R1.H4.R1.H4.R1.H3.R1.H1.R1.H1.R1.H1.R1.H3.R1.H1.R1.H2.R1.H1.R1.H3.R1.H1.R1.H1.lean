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
private def s25043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 57349) (lf 57349)) (node (lf 128105521160329) (lf 139650862661696) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 8117459182130410602508) (lf 14430134419) (lf 14430134419)) (lf 70926084202605)) (node (node (lf 774704907278172292) (lf 1138800) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 104465954029718) (lf 7895981168451274506268) (lf 104465954029718) (lf 104465954029718)) (node (lf 123709890977949) (lf 140751448047696) (lf 123709890977949) (lf 123709890977949)) (lf 9372081034554964132026)) (node (node (lf 51131384569869) (lf 107214866874426) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 954873084245606452) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564942032) (lf 9445777888822361391136) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889590881)) (node (node (lf 1008911880453079196) (lf 136349643374616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1468229558850871302) (lf 108860778528776) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 128108608430249) (lf 3260715))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 7315234853) (lf 15033303136) (lf 7315234853) (lf 7315234853)) (node (lf 118211661586583) (lf 1261594) (lf 118211661586583) (lf 118211661586583)) (lf 2007267)) (node (node (lf 5838725143) (lf 756690508633669660) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 7822176178857304195102) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 8560009910810986151962) (lf 69825498701911) (lf 69825498701911)) (lf 139105067049149)) (node (node (lf 8117414157133615939724) (lf 117661167542358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592315) (lf 9371954901322555981888) (lf 4362592315) (lf 4362592315)) (node (lf 64328477483045) (lf 127556637229126) (lf 64328477483045) (lf 64328477483045)) (lf 141304224751841)) (node (node (lf 88255274414894044026257412) (lf 13423067166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127557309112456) (lf 122054918258696) (lf 127557309112456) (lf 127557309112456)) (lf 16846266603) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 8264843990133075312664) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120967193) (lf 108862657576996) (lf 8120967193) (lf 8120967193)) (lf 16980582645)) (node (node (lf 101715631349897) (lf 878300893987373086) (lf 101715631349897) (lf 101715631349897)) (node (lf 137451705696443) (lf 954873083440300072) (lf 137451705696443) (lf 137451705696443)) (node (lf 1144037465621479582) (lf 8191291202118238208026) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445872510601273245884)) (node (node (lf 122606352326807) (lf 1026943873429831776) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819226783) (lf 1117018065336205412) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 130857453863016) (lf 1892455) (lf 1892455)) (lf 3178761)) (node (node (lf 6641602578041397330052) (lf 116559775957036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027432077) (lf 127552744914956) (lf 14027432077) (lf 14027432077)) (lf 13429788191944845590572) (lf 3260743))) (node (node (node (lf 92919001325701) (lf 12080734260) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702591025317) (lf 1008889886931681304) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846119067) (lf 2097280) (lf 16846119067) (lf 16846119067)) (lf 140754200461496)) (node (node (lf 102815008776339) (lf 1008900883859898412) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977629) (lf 963880282963492908) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 122056528871456) (lf 70925010313297) (lf 70925010313297)) (lf 1153061709118554302)) (node (node (lf 53328528777241) (lf 136348770959472) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695649) (lf 1117015860944175200) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 8781650099156684619868) (lf 1908841) (lf 1908841)) (lf 3195163)) (node (node (lf 15503515783) (lf 138550545711156) (lf 15503515783) (lf 15503515783)) (node (lf 184724396580942) (lf 7305649320498383061004) (lf 184724396580942) (lf 184724396580942)) (lf 69826572574827) (lf 3195229)))) (node (node (node (node (lf 286727) (lf 3178861) (lf 286727) (lf 286727)) (node (lf 1044936279962468488) (lf 15436677222) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 696403) (lf 8191291194421656813580) (lf 696403) (lf 696403)) (lf 70926084202577)) (node (node (lf 7527046286980775231620) (lf 16912572540) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825639449) (lf 6862999529118679597084) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 130856648556636) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492541)) (node (node (lf 103914654638235) (lf 954868683447631936) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557073053) (lf 9298023806540972556346) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564843680) (lf 120957285662756) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70926889394241)) (node (node (lf 303139) (lf 98966515908636) (lf 303139) (lf 303139)) (node (lf 1035945575462789314) (lf 129751499767816) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 136904835670185) (lf 3391797))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 15301738596) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211594469526) (lf 122056126218266) (lf 118211594469526) (lf 118211594469526)) (lf 1859795)) (node (node (lf 14429659287) (lf 864776899690758172) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 8486276979910565527582) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 7674584209669826576410) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653533)) (node (node (lf 2214846491) (lf 139651400097918) (lf 2214846491) (lf 2214846491)) (node (lf 4228341791) (lf 9372062987713613070400) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132963) (lf 122059750096976) (lf 130307766132963) (lf 130307766132963)) (lf 1157564759124410592)) (node (node (lf 99517413499043) (lf 102265856147496) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679555) (lf 8117414143935113560072) (lf 1679555) (lf 1679555)) (lf 1941613) (lf 3440961))) (node (node (node (lf 188423) (lf 10201686040) (lf 188423) (lf 188423)) (node (lf 909359) (lf 900818891721572376) (lf 909359) (lf 909359)) (node (lf 6376104027) (lf 127554355527716) (lf 6376104027) (lf 6376104027)) (lf 16980549861)) (node (node (lf 828750302635278472) (lf 107212987826206) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 109962437984296) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 8707854079378573721626) (lf 6510338141) (lf 6510338141)) (lf 14093889002893577404478)) (node (node (lf 999887088878043286) (lf 1117015865977405536) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1581121) (lf 139651399532656) (lf 1581121) (lf 1581121)) (node (lf 13208364209916567142438) (lf 8781695117560772362300) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3178765)) (node (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 84671790792716) (lf 5436465223) (lf 5436465223)) (lf 139104127639725) (lf 3244363))) (node (node (node (lf 900803497552822404) (lf 12886040640) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134153036562613) (lf 7822131141761518780444) (lf 134153036562613) (lf 134153036562613)) (node (lf 51133398294557) (lf 127555966140476) (lf 51133398294557) (lf 51133398294557)) (lf 8523849851)) (node (node (lf 8043618171440365453450) (lf 1116999921515298860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 1144024268058640428) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838113) (lf 8117414157129253093408) (lf 8657838113) (lf 8657838113)) (lf 2105473)) (node (node (lf 106113677910173) (lf 1135043454868357240) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231151776) (lf 9372063005305799114848) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 9445777922907221852254) (lf 66528037642343) (lf 66528037642343)) (lf 3391773)) (node (node (lf 57727112224777) (lf 123157785346106) (lf 57727112224777) (lf 57727112224777)) (node (lf 184725470445649) (lf 8707601870102859120652) (lf 184725470445649) (lf 184725470445649)) (lf 69826572574767) (lf 3342685)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 1342104577880981538) (lf 17047289982) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14765695186) (lf 9445723834631716569100) (lf 14765695186) (lf 14765695186)) (lf 70926084153425)) (node (node (lf 1216014783430770694) (lf 878287699444989976) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 8120705081) (lf 9297996768450533867548) (lf 8120705081) (lf 8120705081)) (node (lf 139103053652125) (lf 140752387571806) (lf 139103053652125) (lf 139103053652125)) (lf 114852675792889672658288700)) (node (node (lf 121508719730843) (lf 105562445316160) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 1008916280579457088) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 8560136017098110894116) (lf 15504023779) (lf 15504023779)) (lf 70926084087873)) (node (node (lf 124255955353763) (lf 116558702215196) (lf 124255955353763) (lf 124255955353763)) (node (lf 128107132035271) (lf 8559982879317617229832) (lf 128107132035271) (lf 128107132035271)) (lf 1117020816129196200) (lf 3522869))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 16643981424) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120885333) (lf 1310752) (lf 8120885333) (lf 8120885333)) (lf 8121131109)) (node (node (lf 14429708439) (lf 1008913529384468508) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 8265006123018195828766) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 120956614574106) (lf 140202833862875) (lf 140202833862875)) (lf 139104664527037)) (node (node (lf 6375612447) (lf 116561319690324) (lf 6375612447) (lf 6375612447)) (node (lf 8523341855) (lf 1117009269243183188) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132901) (lf 122060555403356) (lf 130307766132901) (lf 130307766132901)) (lf 1157563659344150720)) (node (node (lf 95119098552453) (lf 11275206696) (lf 95119098552453) (lf 95119098552453)) (node (lf 1794243) (lf 87970325725196) (lf 1794243) (lf 1794243)) (lf 68726792478765) (lf 3195205))) (node (node (node (lf 13355786375) (lf 10604339230) (lf 13355786375) (lf 13355786375)) (node (lf 15973343398) (lf 1026930676404617240) (lf 15973343398) (lf 15973343398)) (node (lf 14967087323) (lf 1540156) (lf 14967087323) (lf 14967087323)) (lf 16443547829)) (node (node (lf 32437673631771) (lf 878307491728326696) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311931) (lf 7084360466799689891884) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 90170691190816) (lf 6510338129) (lf 6510338129)) (lf 141304358985919)) (node (node (lf 1318945) (lf 125357412712548) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 1008922872280514644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777063) (lf 9445777909713082318918) (lf 131407277777063) (lf 131407277777063)) (lf 3293453)) (node (node (lf 6912548903) (lf 116559910174766) (lf 6912548903) (lf 6912548903)) (node (lf 6375989319) (lf 8559982881516640485388) (lf 6375989319) (lf 6375989319)) (lf 139104127393965) (lf 3178833))) (node (node (node (lf 900812294652502148) (lf 14228676692) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 516135) (lf 7822176177757792567324) (lf 516135) (lf 516135)) (node (lf 68725718556701) (lf 120959567364166) (lf 68725718556701) (lf 68725718556701)) (lf 16980599019)) (node (node (lf 33537319477275) (lf 878307492533633076) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570745373) (lf 1135001672419770412) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212065) (lf 8191291205416773091360) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841345)) (node (node (lf 123708011454623) (lf 1144052856904466556) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 1144050653250650224) (lf 1728707) (lf 1728707)) (lf 62129454227497) (lf 3309861)) (node (node (lf 10920940896786378440712) (lf 139650460008506) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14027423944) (lf 120955675049996) (lf 14027423944) (lf 14027423944)) (lf 140203773485231) (lf 3277151)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 1342130966965370914) (lf 138552693194836) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1761367) (lf 8707908114877520871436) (lf 1761367) (lf 1761367)) (lf 1007733)) (node (node (lf 14161207443) (lf 107212585173016) (lf 14161207443) (lf 14161207443)) (node (lf 94300641436780481642561560) (lf 9150539909450900865052) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9298167940976811278492) (lf 6936696432321592819738) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768221)) (node (node (lf 121508719730829) (lf 1135012668542779456) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697948) (lf 9150539929242110165056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 129754989428796) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002305)) (node (node (lf 55528357437477) (lf 10469900316) (lf 55528357437477) (lf 55528357437477)) (node (lf 127557309112518) (lf 90169080578056) (lf 127557309112518) (lf 127557309112518)) (lf 893035) (lf 3326265))) (node (node (node (lf 106501) (lf 3539325) (lf 106501) (lf 106501)) (node (lf 103365704188044) (lf 139654620758136) (lf 103365704188044) (lf 103365704188044)) (node (lf 8120885273) (lf 122056528871456) (lf 8120885273) (lf 8120885273)) (lf 8389566549)) (node (node (lf 1677910025) (lf 1116999920441557020) (lf 1677910025) (lf 1677910025)) (node (lf 138001528627387) (lf 900818892795314216) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612375) (lf 130852219371546) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345131196)) (node (node (lf 86441664369572614550798358) (lf 1135023667417153620) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114341567) (lf 1117015866312949856) (lf 17114341567) (lf 17114341567)) (node (lf 1062977070778040484) (lf 127558247841886) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3252619)) (node (node (lf 99517413499013) (lf 98967589650476) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925259) (lf 108861046964236) (lf 1925259) (lf 1925259)) (lf 68726792429613) (lf 3342661))) (node (node (node (lf 1188963496369373188) (lf 11543863340) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11363716799950966136868) (lf 9150539907251877609496) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967070931) (lf 1818718) (lf 14967070931) (lf 14967070931)) (lf 13872528070710125199416)) (node (node (lf 10404369013426366930962) (lf 1144021519011135528) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064438813) (lf 864785693971841068) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332689952801) (lf 9445471644047699640352) (lf 53332689952801) (lf 53332689952801)) (lf 140204578824415)) (node (node (lf 35736342749209) (lf 126456924340326) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 9298185950421209350228) (lf 141300197744801) (lf 141300197744801)) (node (lf 1071984270166999238) (lf 8560289163674697580624) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3244303)) (node (node (lf 11745419427) (lf 105565196386356) (lf 11745419427) (lf 11745419427)) (node (lf 778319) (lf 8117288045344570212364) (lf 778319) (lf 778319)) (lf 1135037413930401964) (lf 3342673))) (node (node (node (lf 147336437276676) (lf 15033983072) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515671) (lf 6641602571436743295004) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 120960238452816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816731)) (node (node (lf 51131384569883) (lf 1116999922052169780) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472891) (lf 8264979113515059462196) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474257) (lf 8707854082677108604960) (lf 141302345474257) (lf 141302345474257)) (lf 70927023743073)) (node (node (lf 123708011454617) (lf 13423018008) (lf 123708011454617) (lf 123708011454617)) (node (lf 21744091140) (lf 76974940848136) (lf 21744091140) (lf 21744091140)) (lf 128108608659657) (lf 3457321)) (node (node (lf 128104447402121) (lf 123158187999296) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 130851279847436) (lf 14430150867) (lf 14430150867)) (lf 139654017663150) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 828755251310133384) (lf 14228717652) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698569875) (lf 8560181039900245147660) (lf 14698569875) (lf 14698569875)) (lf 62129856946257)) (node (node (lf 918820095354028164) (lf 1597552) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 122060555403356) (lf 139103053766869) (lf 139103053766869)) (lf 2072701)) (node (node (lf 10478164998020239958042) (lf 1135009370007896122) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557138605) (lf 1008916279774150708) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714698912) (lf 103365099356196) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70926889590849)) (node (node (lf 1008911880453079192) (lf 139648178307096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127008023060679) (lf 114358336749576) (lf 127008023060679) (lf 127008023060679)) (lf 136904835899593) (lf 3309867))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 4094009357) (lf 136354475212896) (lf 4094009357) (lf 4094009357)) (node (lf 122609976533143) (lf 103364428267546) (lf 122609976533143) (lf 122609976533143)) (lf 2007251)) (node (node (lf 10268893331) (lf 810733704162213916) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 8264898036627138740254) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 8707583863400931000346) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719085)) (node (node (lf 990895282651873420) (lf 123158725681248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 1116998268758130752) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 129755660517446) (lf 7047258149) (lf 7047258149)) (lf 141304224751809)) (node (node (lf 95119098552483) (lf 123155906297886) (lf 95119098552483) (lf 95119098552483)) (node (lf 745551) (lf 127552476479496) (lf 745551) (lf 745551)) (lf 16040943843) (lf 3350935))) (node (node (node (lf 90169349832837) (lf 3473791) (lf 90169349832837) (lf 90169349832837)) (node (lf 1433647) (lf 8264852997332330070040) (lf 1433647) (lf 1433647)) (node (lf 1549291054145634328) (lf 114360215797796) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16712114405)) (node (node (lf 87971199107208) (lf 864777999202385950) (lf 87971199107208) (lf 87971199107208)) (node (lf 1126004373065261210) (lf 1008916278968844328) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1144037465621446814) (lf 8560226083593100328986) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2089087)) (node (node (lf 122608365609119) (lf 123154631360608) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325167) (lf 126457259884646) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 130857722298476) (lf 61029942616135) (lf 61029942616135)) (lf 3211529)) (node (node (lf 8412526040113757855906) (lf 123156845821996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15906611405) (lf 130851279847436) (lf 15906611405) (lf 15906611405)) (lf 13429788193594314358828) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 13087703092) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702859460773) (lf 9150593950447406153752) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 114361826410556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 136905574121656)) (node (node (lf 6862900449933387776138) (lf 1008913530458210348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311925) (lf 1008916279237279788) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 127554087092256) (lf 53332555735073) (lf 53332555735073)) (lf 1153061709118423230)) (node (node (lf 53330676293657) (lf 136352529055856) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118368) (lf 1135030259722092640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129454243941) (lf 9445732885811436437596) (lf 62129454243941) (lf 62129454243941)) (lf 3244315)) (node (node (lf 1384489) (lf 105565599039546) (lf 1384489) (lf 1384489)) (node (lf 184725470322766) (lf 7674584201973245181964) (lf 184725470322766) (lf 184725470322766)) (lf 62129856929839) (lf 3244381)))) (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (node (lf 1044936279962452104) (lf 1638512) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6241820755) (lf 8560226075896518934540) (lf 6241820755) (lf 6241820755)) (lf 70926084186217)) (node (node (lf 148439304486918) (lf 16913031292) (lf 148439304486918) (lf 148439304486918)) (node (lf 8120639541) (lf 7084360458003596869660) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218701) (lf 140752253354076) (lf 139103322218701) (lf 139103322218701)) (lf 70926889361469)) (node (node (lf 121506840682651) (lf 1008911878976176192) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472877) (lf 9150539925943575281722) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214430625952) (lf 122056797306916) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926621089889)) (node (node (lf 11208532131) (lf 102265050841116) (lf 11208532131) (lf 11208532131)) (node (lf 963880284776317062) (lf 6936669400828223897608) (lf 963880284776317062) (lf 963880284776317062)) (lf 1117020816129425608) (lf 3424565))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 59927477723173) (lf 136354743648356) (lf 59927477723173) (lf 59927477723173)) (node (lf 122060220711062) (lf 129752707727386) (lf 122060220711062) (lf 122060220711062)) (lf 137455329886418)) (node (node (lf 10671546515) (lf 954848892238331932) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 774706004842872862) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 8191093043734633545754) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653501)) (node (node (lf 52229017165851) (lf 963886881576763476) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 1008922878186094676) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425509) (lf 127557308317776) (lf 128108474425509) (lf 128108474425509)) (lf 1157564759124410560)) (node (node (lf 125905692565667) (lf 13423149096) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794253) (lf 8560136001704948105224) (lf 1794253) (lf 1794253)) (lf 62129722712165) (lf 3522881))) (node (node (node (lf 581639) (lf 13087473688) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 8264952076524132401176) (lf 7449468967) (lf 7449468967)) (node (lf 8255152219) (lf 129753378816036) (lf 8255152219) (lf 8255152219)) (lf 16980549845)) (node (node (lf 101165808427144) (lf 1134993976845107230) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026805) (lf 1117002670025932840) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 8560289133987883630618) (lf 53332690051153) (lf 53332690051153)) (lf 14093889002893577273406)) (node (node (lf 999903581619609754) (lf 1135030264486920288) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 70922862567457) (lf 1144050658216755320) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777123) (lf 8117504250012521594950) (lf 131407277777123) (lf 131407277777123)) (lf 3195149)) (node (node (lf 8412526040113757855876) (lf 138550008840236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6376005711) (lf 6936669403027247153164) (lf 6376005711) (lf 6376005711)) (lf 139104127590605) (lf 3260747))) (node (node (node (lf 900812293645844612) (lf 13087801408) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134152768102564) (lf 7895918118056491204636) (lf 134152768102564) (lf 134152768102564)) (node (lf 68725987057749) (lf 130854501072956) (lf 68725987057749) (lf 68725987057749)) (lf 8389615675)) (node (node (lf 8043618172539877081226) (lf 1135014320024813612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33538661785629) (lf 8265096202707324796972) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010214945) (lf 8191201133424225517600) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841401)) (node (node (lf 123705863954589) (lf 1135043458626453624) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119008) (lf 1117018059967430756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454243881) (lf 9445795942803289505896) (lf 62129454243881) (lf 62129454243881)) (lf 3490077)) (node (node (lf 10920940896786378440740) (lf 12483166266) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 123709085556937) (lf 103363488743436) (lf 123709085556937) (lf 123709085556937)) (lf 69826438291503) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 1342130966160048162) (lf 123159530176596) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16376307922) (lf 8560289126291302236172) (lf 16376307922) (lf 16376307922)) (lf 13577380161132323242088)) (node (node (lf 1204243) (lf 109964250251288) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 8265006121918684200988) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 129757942218856) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672121417788)) (node (node (lf 103914654638221) (lf 107215269527616) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 109964048597056) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 8117504231320823922724) (lf 15772475619) (lf 15772475619)) (lf 116061638510494949099438144)) (node (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 9445426594857286320136) (lf 114912455614601) (lf 114912455614601)) (lf 1117020815994978472) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 16912449648) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167513) (lf 103364830920736) (lf 5839167513) (lf 5839167513)) (lf 8121131093)) (node (node (lf 14429642887) (lf 85771236016156) (lf 14429642887) (lf 14429642887)) (node (lf 4094124059) (lf 109961766895646) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862871) (lf 122056126218266) (lf 140202833862871) (lf 140202833862871)) (lf 139104664395965)) (node (node (lf 6375596059) (lf 1117009265149542484) (lf 6375596059) (lf 6375596059)) (node (lf 12953575611) (lf 1144030867007455316) (lf 12953575611) (lf 12953575611)) (node (lf 134705812644005) (lf 127558113624156) (lf 134705812644005) (lf 134705812644005)) (lf 3162371)) (node (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315)) (lf 68727060930661) (lf 3227973))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (node (lf 15973466287) (lf 109961364242456) (lf 15973466287) (lf 15973466287)) (node (lf 14832853203) (lf 1622086) (lf 14832853203) (lf 14832853203)) (lf 16443416757)) (node (node (lf 10404224882845128286226) (lf 107213658914856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838175) (lf 6936714450018637217824) (lf 8657838175) (lf 8657838175)) (lf 141304358887647)) (node (node (lf 18144022470681) (lf 1117018065000661092) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705568800) (lf 9150593983432754987092) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 128108608413863) (lf 8191345275000580702288) (lf 128108608413863) (lf 128108608413863)) (lf 3326221)) (node (node (lf 6912598055) (lf 123156980039726) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 6051252709085342334988) (lf 7449731143) (lf 7449731143)) (lf 1135037413930598604) (lf 3211601))) (node (node (node (lf 1155211) (lf 14362435670) (lf 1155211) (lf 1155211)) (node (lf 1396149973103722518) (lf 8412471988117571960860) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12839492374438441861204) (lf 122059079008326) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980599003)) (node (node (lf 51129505521691) (lf 954870335466537012) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557187765) (lf 1144008871808729132) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490641) (lf 9445669802431304302624) (lf 141302345490641) (lf 141302345490641)) (lf 70927023808625)) (node (node (lf 106113677893785) (lf 95667712540696) (lf 106113677893785) (lf 106113677893785)) (node (lf 1859779) (lf 1144052852273938544) (lf 1859779) (lf 1859779)) (lf 66527500738601) (lf 3375401)) (node (node (lf 10920940896786378424328) (lf 13423345728) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15034097868) (lf 122055186694156) (lf 15034097868) (lf 15034097868)) (lf 140203773452463) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 6376054855) (lf 9445777877827245113356) (lf 6376054855) (lf 6376054855)) (lf 1007715)) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 1026906484464451612) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 7674566195271317061658) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224768189)) (node (node (lf 846764701413228684) (lf 1135014321366990912) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808194401632412) (lf 1008911877164236864) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 114362497499206) (lf 1876069) (lf 1876069)) (lf 141304358969569)) (node (node (lf 55528894308389) (lf 136349911810076) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362699792520) (lf 108860778528776) (lf 114362699792520) (lf 114362699792520)) (lf 909419) (lf 3359035))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 129754989961380) (lf 139654889193596) (lf 129754989961380) (lf 129754989961380)) (node (lf 8120967253) (lf 127554087092256) (lf 8120967253) (lf 8120967253)) (lf 8389566517)) (node (node (lf 31338296188937) (lf 1134992877333479452) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001394393243) (lf 900822191330246696) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 8117414153830718210074) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345000124)) (node (node (lf 88521357615255) (lf 1144030862913814612) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325103) (lf 1135030264822464608) (lf 12819325103) (lf 12819325103)) (node (lf 1099005867797004452) (lf 129757271130206) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3318163)) (node (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173263921290) (lf 114358605185036) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 13429788193594314408036) (lf 3162439))) (node (node (node (lf 1188972292462395396) (lf 13087637548) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1387172460931514421) (lf 8265105198911463276568) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16846151899) (lf 1900648) (lf 16846151899) (lf 16846151899)) (lf 141303956185273)) (node (node (lf 102815008792731) (lf 878300894926897196) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860077) (lf 9150449846254446313516) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 108862389141536) (lf 6510321745) (lf 6510321745)) (lf 140204578824383)) (node (node (lf 53328528793625) (lf 1117019164512288870) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557171361) (lf 1117009263874408532) (lf 106115557171361) (lf 106115557171361)) (node (lf 1071984270166999206) (lf 9445732879214366670928) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3326223)) (node (node (lf 15503515811) (lf 13423247412) (lf 15503515811) (lf 15503515811)) (node (lf 909391) (lf 8191075021639542636556) (lf 909391) (lf 909391)) (lf 9298226494919463764140) (lf 3227993))) (node (node (node (lf 147337511018500) (lf 15302418532) (lf 147337511018500) (lf 147337511018500)) (node (lf 1564839) (lf 6862963500321660567580) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 122059750096976) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17114816699)) (node (node (lf 33537319477261) (lf 1135014320561684532) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665325) (lf 9297996781644673400884) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890896033) (lf 9445723845626832846880) (lf 123709890896033) (lf 123709890896033)) (lf 70927023743041)) (node (node (lf 864779649745649816) (lf 116558433779736) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 178127595274244) (lf 9445363544462503018504) (lf 178127595274244) (lf 178127595274244)) (lf 128108608659625) (lf 3162411)) (node (node (lf 101716168319113) (lf 12885819456) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698586323) (lf 8117414146134136815628) (lf 14698586323) (lf 14698586323)) (lf 139654017630382) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (node (lf 1044936279962468516) (lf 15034024032) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8043744303020015894674) (lf 9445624755439914237964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926084202601)) (node (node (lf 918828891447050372) (lf 16644137080) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543157) (lf 9297933718055750565916) (lf 4362543157) (lf 4362543157)) (node (lf 123709890928845) (lf 127558113624156) (lf 123709890928845) (lf 123709890928845)) (lf 70926889607277)) (node (node (lf 10478164998020038606860) (lf 1144021520219095098) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557138589) (lf 9298167918430513791028) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564941984) (lf 108862657576996) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889525345)) (node (node (lf 1008911880453062808) (lf 92369446043676) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127007083520135) (lf 120955406614536) (lf 127007083520135) (lf 127007083520135)) (lf 136904835899561) (lf 3326251))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 7315365933) (lf 138553498501216) (lf 7315365933) (lf 7315365933)) (node (lf 122060220809414) (lf 108861986488346) (lf 122060220809414) (lf 122060220809414)) (lf 2056419)) (node (node (lf 10671562903) (lf 878300893853155356) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 7084324430306089467934) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 90170288537626) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719069)) (node (node (lf 990895282853224588) (lf 13423370352) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362592287) (lf 1144019866925006912) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 130855172161606) (lf 7315693605) (lf 7315693605)) (lf 141304224555201)) (node (node (lf 99517145063587) (lf 10604118046) (lf 99517145063587) (lf 99517145063587)) (node (lf 876635) (lf 129751499767816) (lf 876635) (lf 876635)) (lf 16846282987) (lf 3375425))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 385063) (lf 900814493674995736) (lf 385063) (lf 385063)) (node (lf 1549304248956256280) (lf 120957285662756) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16712114389)) (node (node (lf 101165808427158) (lf 954870333990141982) (lf 101165808427158) (lf 101165808427158)) (node (lf 137451571470490) (lf 1026930677478359080) (lf 137451571470490) (lf 137451571470490)) (node (lf 1144036915530088606) (lf 8191345245313766752282) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023726687)) (node (node (lf 122606218076311) (lf 123158389456992) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 1117019164847833190) (lf 17114325151) (lf 17114325151)) (node (lf 13208364209916567371814) (lf 140753327095916) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 125355869110316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832738445) (lf 140746884644876) (lf 14832738445) (lf 14832738445)) (lf 139104127639781) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 12483387450) (lf 110512261243017) (lf 110512261243017)) (node (lf 103366442524836) (lf 6346391615862070296604) (lf 103366442524836) (lf 103366442524836)) (node (lf 1810525) (lf 120958896275516) (lf 1810525) (lf 1810525)) (lf 140754200363192)) (node (node (lf 8043492070650799079562) (lf 1026927928967725100) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221912093) (lf 1026930677746794540) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838161) (lf 129753110380576) (lf 8657838161) (lf 8657838161)) (lf 1153061708313116862)) (node (node (lf 10625756967207516209176) (lf 138551552344176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1153027620231151800) (lf 1144037459111051360) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500755045) (lf 9445777921807710224476) (lf 66527500755045) (lf 66527500755045)) (lf 3277083)) (node (node (lf 22542605918217) (lf 13423296570) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890756686) (lf 8117306059743079727116) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 69826572574823) (lf 3277149)))) (node (node (node (node (lf 1161947396767268868) (lf 3244397) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3959808045) (lf 16644636792) (lf 3959808045) (lf 3959808045)) (node (lf 761941) (lf 9445669791436188024844) (lf 761941) (lf 761941)) (lf 62129722695761)) (node (node (lf 148439304617990) (lf 17046790270) (lf 148439304617990) (lf 148439304617990)) (node (lf 4362543145) (lf 9297969746852769595420) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 127558247841886) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 103914386186381) (lf 1026927930309902400) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 9298167921729048674362) (lf 139101174472861) (lf 139101174472861)) (node (lf 1859683) (lf 129753378816036) (lf 1859683) (lf 1859683)) (lf 70926621089857)) (node (node (lf 15235063971) (lf 105563585773596) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 8117261021547782684680) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1117020816129425576) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 15435956326) (lf 59926403915789) (lf 59926403915789)) (node (lf 999917328870719638) (lf 130852219371546) (lf 999917328870719638) (lf 999917328870719638)) (lf 2007157)) (node (node (lf 14429642899) (lf 963856091493089308) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 9371720695450234617886) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 108861986488346) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224522429)) (node (node (lf 2214846487) (lf 1008922877850550356) (lf 2214846487) (lf 2214846487)) (node (lf 4228243487) (lf 1026937276695609428) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 129756331606096) (lf 130307497681061) (lf 130307497681061)) (lf 1157564759124213952)) (node (node (lf 125906229436579) (lf 123156577386536) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925325) (lf 8560226073697495678984) (lf 1925325) (lf 1925325)) (lf 68727060930667) (lf 3547567))) (node (node (node (lf 10134560903) (lf 10470121500) (lf 10134560903) (lf 10134560903)) (node (lf 7449600047) (lf 8265006119719660945432) (lf 7449600047) (lf 7449600047)) (node (lf 6241869851) (lf 130852890460196) (lf 6241869851) (lf 6241869851)) (lf 16980549813)) (node (node (lf 1269787) (lf 1144001176099864606) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 1144024267790204968) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329693) (lf 9445732849527552720922) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985967)) (node (node (lf 999903581619609750) (lf 1144037463741677664) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11806208975238779568160) (lf 8265105231896812109908) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 128108608643271) (lf 8191291226307494019142) (lf 128108608643271) (lf 128108608643271)) (lf 3244301)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 8117261023746805940236) (lf 7449747535) (lf 7449747535)) (lf 139104127590573) (lf 3293515))) (node (node (node (lf 7379454317793297612932) (lf 1638539) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134153036538020) (lf 8264852999531353325596) (lf 134153036538020) (lf 134153036538020)) (node (lf 53332555767837) (lf 140750105870396) (lf 53332555767837) (lf 53332555767837)) (lf 8523833403)) (node (node (lf 1286173) (lf 107214061568046) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 9298113870836938735660) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212113) (lf 8560136014899087638560) (lf 123710025212113) (lf 123710025212113)) (lf 70927023841393)) (node (node (lf 106113677910169) (lf 1144050654123114616) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620096901280) (lf 1135032458745348196) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 66527500754985) (lf 9445804950002544263272) (lf 66527500754985) (lf 66527500754985)) (lf 3490079)) (node (node (lf 10920940888539839889416) (lf 136351925076026) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 123159329734856) (lf 108861046964236) (lf 123159329734856) (lf 123159329734856)) (lf 110620845065368920025317422) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 1342130966965370924) (lf 125358553464916) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 134155184283858) (lf 8781650055176219508748) (lf 134155184283858) (lf 134155184283858)) (lf 13577380161132323209296)) (node (node (lf 1234031379621265427) (lf 954870333587488792) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 8120639529) (lf 9298023790048298139676) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 140753058660456) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792886373586534460)) (node (node (lf 121506840682637) (lf 1116998270033264704) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084401006900703232156) (lf 1117002671636545600) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 8191291207615796346916) (lf 15504007331) (lf 15504007331)) (lf 141304359002361)) (node (node (lf 55528088969251) (lf 123155772080156) (lf 55528088969251) (lf 55528088969251)) (node (lf 128106595147913) (lf 6936696422425988169736) (lf 128106595147913) (lf 128106595147913)) (lf 1925227) (lf 3408183))) (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (node (lf 130303739076749) (lf 17046683760) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967255) (lf 114359947362336) (lf 8120967255) (lf 8120967255)) (lf 8121131061)) (node (node (lf 7895918115861830975622) (lf 107212853608476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091610) (lf 9150539910550412492830) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 123710025162911) (lf 127553684439066) (lf 123710025162911) (lf 123710025162911)) (lf 139104127525053)) (node (node (lf 6375596055) (lf 1117009268907638868) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 1026943873765376096) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 129757136912476) (lf 134706081079461) (lf 134706081079461)) (lf 3195139)) (node (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 1146892) (lf 1925339) (lf 1925339)) (lf 62129722662957) (lf 3260741))) (node (node (node (lf 13356032135) (lf 11275427880) (lf 13356032135) (lf 13356032135)) (node (lf 130854635823270) (lf 7896161310237346398232) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846135515) (lf 1704016) (lf 16846135515) (lf 16846135515)) (lf 9298276040562678857908)) (node (node (lf 10404368998033204142098) (lf 1116999921246863400) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504349) (lf 7084387488397454164012) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338081) (lf 8191093047033168429088) (lf 6510338081) (lf 6510338081)) (lf 141304358887615)) (node (node (lf 35736342749213) (lf 1135032463510175844) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664571351072) (lf 9298167936022699835476) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 131407143526599) (lf 8560280156475442823248) (lf 131407143526599) (lf 131407143526599)) (lf 3162383)) (node (node (lf 11745435815) (lf 11677859886) (lf 11745435815) (lf 11745435815)) (node (lf 647239) (lf 87970325725196) (lf 647239) (lf 647239)) (lf 1135037413930598572) (lf 3244369))) (node (node (node (lf 1269899) (lf 14362894422) (lf 1269899) (lf 1269899)) (node (lf 1564857) (lf 756690506821730332) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 127556637229126) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980598971)) (node (node (lf 33537051025421) (lf 1026927929504596020) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187757) (lf 1008901981559586862) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025113761) (lf 8191345248612301635616) (lf 123710025113761) (lf 123710025113761)) (lf 70927023808609)) (node (node (lf 123705863938201) (lf 102264782405656) (lf 123705863938201) (lf 123705863938201)) (node (lf 21744091220) (lf 9372081032898448162936) (lf 21744091220) (lf 21744091220)) (lf 66528037642281) (lf 3408169)) (node (node (lf 92919941079177) (lf 116561118134336) (lf 92919941079177) (lf 92919941079177)) (node (lf 15034097864) (lf 127552744914956) (lf 15034097864) (lf 15034097864)) (lf 139654017663206) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 125359358771296) (lf 4094009381) (lf 4094009381)) (node (lf 122609976631495) (lf 87971265249306) (lf 122609976631495) (lf 122609976631495)) (lf 1666398940121808978)) (node (node (lf 115459056910483) (lf 711654512359882780) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416622761) (lf 9150611967044938924060) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 8117288053041151606810) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139105067180253)) (node (node (lf 990879889489084556) (lf 1144019867797536832) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298010295745849426076) (lf 9150593972437638709312) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315726437) (lf 120959567364166) (lf 7315726437) (lf 7315726437)) (lf 141304358969537)) (node (node (lf 55528894341157) (lf 138548935098396) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249747592) (lf 114358336749576) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040960235) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 129753983254668) (lf 5829873772398985314328) (lf 129753983254668) (lf 129753983254668)) (node (lf 6510256153) (lf 1343524) (lf 6510256153) (lf 6510256153)) (lf 7852564565)) (node (node (lf 2214797321) (lf 1135014318951071772) (lf 2214797321) (lf 2214797321)) (node (lf 138001528610971) (lf 7822257249148155150376) (lf 138001528610971) (lf 138001528610971)) (node (lf 1144037465621479638) (lf 8560136011600552755226) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445872513899808129212)) (node (node (lf 105014166282395) (lf 117660831318102) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 1144037464077221984) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 130856782774366) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567)) (node (node (lf 125905692565637) (lf 105564659515436) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832771277) (lf 120955675049996) (lf 14832771277) (lf 14832771277)) (lf 13429734148749317144620) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 11678081070) (lf 92919001325703) (lf 92919001325703)) (node (lf 1387172460663054372) (lf 9150548914451132366872) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 14967070875) (lf 1933420) (lf 14967070875) (lf 14967070875)) (lf 140754200461544)) (node (node (lf 102814874558611) (lf 837764098019508268) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723570860061) (lf 9298023798844391161900) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 114359947362336) (lf 8657838173) (lf 8657838173)) (lf 140203773386943)) (node (node (lf 53330676293663) (lf 1135033563021803622) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197728441) (lf 9372062998708729348180) (lf 141300197728441) (lf 141300197728441)) (node (lf 1044962122311188646) (lf 9445777915210640457808) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391763)) (node (node (lf 11745419399) (lf 123157382692916) (lf 11745419399) (lf 11745419399)) (node (lf 1712209) (lf 8560009903114404757516) (lf 1712209) (lf 1712209)) (lf 1135037413527748780) (lf 3277145))) (node (node (node (lf 147337511141389) (lf 15436177510) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564823) (lf 7084324429206577840156) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 127557308317776) (lf 123709890978005) (lf 123709890978005)) (lf 16846250171)) (node (node (lf 51129505521677) (lf 1144021519816441908) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021045) (lf 8265006135112823734324) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474209) (lf 8781650066171335786528) (lf 141302345474209) (lf 141302345474209)) (lf 70927023611969)) (node (node (lf 1008894837821505688) (lf 123155503644696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 90169080578056) (lf 1630279) (lf 1630279)) (lf 136904835915977) (lf 3195179)) (node (node (lf 128105521160357) (lf 136352327729216) (lf 128105521160357) (lf 128105521160357)) (node (lf 14295916691) (lf 8560136003903971360780) (lf 14295916691) (lf 14295916691)) (lf 1144045712696983726) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3539303) (lf 155655) (lf 155655)) (node (lf 1044928033423917192) (lf 15302459492) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1744981) (lf 8117504218126684389388) (lf 1744981) (lf 1744981)) (lf 62129856913489)) (node (node (lf 918828892453707914) (lf 16644595832) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825639465) (lf 9371720694350722990108) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 129757136912476) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492573)) (node (node (lf 88521223397517) (lf 109964250579008) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472885) (lf 8265006138411358617658) (lf 139101174472885) (lf 139101174472885)) (node (lf 9445746397716005126304) (lf 114360215797796) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70926889525313)) (node (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 127008023044231) (lf 122054918258696) (lf 127008023044231) (lf 127008023044231)) (lf 128108474212521) (lf 3375413))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 139653010145376) (lf 7315234829) (lf 7315234829)) (node (lf 122060220809366) (lf 120956614574106) (lf 122060220809366) (lf 122060220809366)) (lf 2056403)) (node (node (lf 10268893319) (lf 837755301926486044) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 900814494077648926) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938719) (lf 6936714446720102334490) (lf 52232909938719) (lf 52232909938719)) (lf 141304224719037)) (node (node (lf 1302559) (lf 138551888470140) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 9298276011418640646208) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280612) (lf 120960238452816) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141303956119745)) (node (node (lf 125905424130211) (lf 136350046027806) (lf 125905424130211) (lf 125905424130211)) (node (lf 181426532859982) (lf 130851011411976) (lf 181426532859982) (lf 181426532859982)) (lf 1126030764565946594) (lf 3408193))) (node (node (node (lf 4764803079) (lf 3309953) (lf 4764803079) (lf 4764803079)) (node (lf 516143) (lf 8264916047727113371672) (lf 516143) (lf 516143)) (node (lf 1794139) (lf 122056797306916) (lf 1794139) (lf 1794139)) (lf 16712114357)) (node (node (lf 101165338640520) (lf 1008893187278503966) (lf 101165338640520) (lf 101165338640520)) (node (lf 137451705688218) (lf 1035937876733116456) (lf 137451705688218) (lf 137451705688218)) (node (lf 1843297) (lf 8560280126788628873242) (lf 1843297) (lf 1843297)) (lf 70927023726655)) (node (node (lf 855771900802187414) (lf 1117015862219309152) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9371810785588751483038) (lf 136352864600176) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208337187768711561254) (lf 8560280145480326545468) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3326217)) (node (node (lf 8412526037914533249156) (lf 11543642156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906480269) (lf 5903651734897633214476) (lf 15906480269) (lf 15906480269)) (lf 130307900350637) (lf 3195211))) (node (node (node (lf 756688309476966532) (lf 13087752250) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1098981675520925860) (lf 7084261378811794538524) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725718605909) (lf 122058407919676) (lf 68725718605909) (lf 68725718605909)) (lf 2056315)) (node (node (lf 8043618172539944263818) (lf 107213927350316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311917) (lf 1117002670294368300) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510223393) (lf 130852622024736) (lf 6510223393) (lf 6510223393)) (lf 1148555359906676926)) (node (node (lf 88521357631641) (lf 139651063988336) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602264933595545760) (lf 9298276029010826690656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273498665) (lf 8781713149551467921500) (lf 57731273498665) (lf 57731273498665)) (lf 3326235)) (node (node (lf 31338833158153) (lf 116560715481146) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513271053890756686) (lf 8560027917512914272268) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 62129856897071) (lf 3293533)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 7181033517) (lf 16913072252) (lf 7181033517) (lf 7181033517)) (node (lf 134155184283858) (lf 8191345237617185357836) (lf 134155184283858) (lf 134155184283858)) (lf 70926084186193)) (node (node (lf 148439304618014) (lf 17047249022) (lf 148439304618014) (lf 148439304618014)) (node (lf 4362543129) (lf 7084387479601361141788) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 130856782774366) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658419772)) (node (node (lf 121506572230797) (lf 1035935129564659776) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971885) (lf 954873085050912832) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 130852890460196) (lf 6913040483) (lf 6913040483)) (lf 70926620958785)) (node (node (lf 15235080355) (lf 13423050780) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 8191047997842755108872) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1049465172316979368) (lf 3506485))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 59927477723149) (lf 136354877866086) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272597) (lf 140747824168986) (lf 6510272597) (lf 6510272597)) (lf 8389599349)) (node (node (lf 10671546503) (lf 1008892087766876188) (lf 10671546503) (lf 10671546503)) (node (lf 9150449853405299277976) (lf 9371729702649489375262) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195735) (lf 114359544709146) (lf 123710025195735) (lf 123710025195735)) (lf 139104664527069)) (node (node (lf 4228128799) (lf 116557561593940) (lf 4228128799) (lf 4228128799)) (node (lf 8523341871) (lf 116561655234644) (lf 8523341871) (lf 8523341871)) (node (lf 134706081112293) (lf 130855843250256) (lf 134706081112293) (lf 134706081112293)) (lf 1157564758855778496)) (node (node (lf 99517413531813) (lf 125355600674856) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679499) (lf 84671790792716) (lf 1679499) (lf 1679499)) (lf 68726792478821) (lf 3178821))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (node (lf 12752117926) (lf 864774698855563288) (lf 12752117926) (lf 12752117926)) (node (lf 6376087579) (lf 140748495257636) (lf 6376087579) (lf 6376087579)) (lf 16443547861)) (node (node (lf 17044376608787) (lf 1144021518340046878) (lf 17044376608787) (lf 17044376608787)) (node (lf 35738222026781) (lf 6862999537914772619308) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051105) (lf 9445777885523826507802) (lf 53332690051105) (lf 53332690051105)) (lf 141304358985951)) (node (node (lf 999903581552459926) (lf 1035953271707844708) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601592) (lf 9150548947436481200212) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407277777095) (lf 9445723866517553774662) (lf 131407277777095) (lf 131407277777095)) (lf 3260685)) (node (node (lf 3154452519) (lf 13423198254) (lf 3154452519) (lf 3154452519)) (node (lf 663631) (lf 8191048000041778364428) (lf 663631) (lf 663631)) (lf 130307497500845) (lf 3342667))) (node (node (node (lf 900812294652502150) (lf 1638595) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 466983) (lf 9150296715071022415900) (lf 466983) (lf 466983)) (node (lf 68725987057693) (lf 114362497499206) (lf 68725987057693) (lf 68725987057693)) (lf 17114833147)) (node (node (lf 18143888236557) (lf 837768496066019380) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810909) (lf 9298167914032467279916) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 8117504229121800667168) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841377)) (node (node (lf 123705863954585) (lf 1144052853146370172) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 1135043453861691504) (lf 1630403) (lf 1630403)) (lf 66528037642341) (lf 3326241)) (node (node (lf 89464347826474012186542088) (lf 138550948364346) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 123159329734856) (lf 114358605185036) (lf 123159329734856) (lf 123159329734856)) (lf 110621361578709332567638062) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 1342130966965354530) (lf 14227996756) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16376365269) (lf 9445732841830971326476) (lf 16376365269) (lf 16376365269)) (lf 13577380161132188991568)) (node (node (lf 10403111059) (lf 1008913529116033048) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 8412670146501176623132) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 130857722298476) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224768237)) (node (node (lf 121508719763613) (lf 1116999922857476160) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697964) (lf 1144024269400817728) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772442787) (lf 9445732855025110859812) (lf 15772442787) (lf 15772442787)) (lf 141304359002337)) (node (node (lf 29140078370853) (lf 125354795368476) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 8117288043145546956808) (lf 128107132035209) (lf 128107132035209)) (lf 7449976939) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 138555109113976) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510272537) (lf 120957017227296) (lf 6510272537) (lf 6510272537)) (lf 8389566565)) (node (node (lf 1253401) (lf 1116978478823964700) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 8412724190796216795166) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 129752707727386) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131228)) (node (node (lf 6375858207) (lf 1135023663659057236) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 123158725001312) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611234) (lf 130856648556636) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3227907)) (node (node (lf 125905424130181) (lf 139649252048936) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794187) (lf 103363488743436) (lf 1794187) (lf 1794187)) (lf 68727060930605) (lf 3293509))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (node (lf 33538930286629) (lf 8265096191712208519192) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853147) (lf 1802332) (lf 14832853147) (lf 14832853147)) (lf 8658034793)) (node (node (lf 10404369013426501156891) (lf 1135014319756378152) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860085) (lf 9297996777246626889772) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 8560027928508030550048) (lf 70925010329681) (lf 70925010329681)) (lf 141304358756543)) (node (node (lf 53328528793629) (lf 1144039662764933220) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691421857) (lf 1026937270790029396) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 9445723872015111913552) (lf 131407143297191) (lf 131407143297191)) (lf 3211535)) (node (node (lf 15503532199) (lf 102266661453876) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 6936696424625011425292) (lf 7449862223) (lf 7449862223)) (lf 1067481769849749676) (lf 3293521))) (node (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 9150341751067296202780) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 140750776959046) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816747)) (node (node (lf 51129237069837) (lf 107214464221236) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187741) (lf 7084387492795500675124) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490593) (lf 8560280130087163756576) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 105563317338136) (lf 123708011454621) (lf 123708011454621)) (node (lf 21743960068) (lf 76974940848136) (lf 21743960068) (lf 21743960068)) (lf 136904835916005) (lf 3424553)) (node (node (lf 128104447402149) (lf 117660629778496) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 129751768203276) (lf 5839167571) (lf 5839167571)) (lf 131407344877742) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 126458870415456) (lf 3020201997) (lf 3020201997)) (node (lf 122609976631447) (lf 90170288537626) (lf 122609976631447) (lf 122609976631447)) (lf 2056437)) (node (node (lf 2080579607) (lf 878288799225069596) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 1116978477548830748) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 8191075029336124031002) (lf 1826911) (lf 1826911)) (lf 139105067180221)) (node (node (lf 990895282853224602) (lf 116561655914580) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808193998979228) (lf 9298167925027583557696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430971941) (lf 122059079008326) (lf 59930430971941) (lf 59930430971941)) (lf 141304358772929)) (node (node (lf 88255274378863047984037892) (lf 139648446742556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127556839325832) (lf 120955406614536) (lf 127556839325832) (lf 127556839325832)) (lf 15906726115) (lf 3506491))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 129754989961356) (lf 7084252369413516525592) (lf 129754989961356) (lf 129754989961356)) (node (lf 8120868889) (lf 103365099356196) (lf 8120868889) (lf 8120868889)) (lf 7852433461)) (node (node (lf 88520954929289) (lf 878296495940796446) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466222637210) (lf 900825489865179176) (lf 104466222637210) (lf 104466222637210)) (node (lf 1008928926708973726) (lf 8117504225823265783834) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9335178535360133824700)) (node (node (lf 122606352326811) (lf 1144031966183538774) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325179) (lf 125357748256868) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611172) (lf 129757942218856) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3383707)) (node (node (lf 125906229436549) (lf 13423181868) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906513101) (lf 122055186694156) (lf 15906513101) (lf 15906513101)) (lf 13429788193594314407980) (lf 3227975))) (node (node (node (lf 110511187370119) (lf 13087653934) (lf 110511187370119) (lf 110511187370119)) (node (lf 103916265447589) (lf 8412724187497681911832) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 1949806) (lf 14698569883) (lf 14698569883)) (lf 1153058410180968632)) (node (node (lf 120407060603027) (lf 878304193461829676) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738221977645) (lf 954873083708735532) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321697) (lf 120957017227296) (lf 6510321697) (lf 6510321697)) (lf 1153061709118554334)) (node (node (lf 35736342732825) (lf 1144040762276560998) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197728417) (lf 9150593984532266614870) (lf 141300197728417) (lf 141300197728417)) (node (lf 1071983720075411622) (lf 8560289170271767347292) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162395)) (node (node (lf 15503581351) (lf 12080513076) (lf 15503581351) (lf 15503581351)) (node (lf 1513271053890756686) (lf 90169349013516) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1957999) (lf 3178845))) (node (node (node (lf 1206988891270258692) (lf 15436636262) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1368215) (lf 7822194192156302082076) (lf 1368215) (lf 1368215)) (node (lf 139103322218715) (lf 130855843250256) (lf 139103322218715) (lf 139103322218715)) (lf 16846119099)) (node (node (lf 51131384602653) (lf 864793392365174842) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 9298023803242437673012) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345375905) (lf 9445732852826087604256) (lf 141302345375905) (lf 141302345375905)) (lf 70926889590897)) (node (node (lf 8265006124671624773784) (lf 126454038577176) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1468220762757849094) (lf 1114120) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 136904835915945) (lf 3244331)) (node (node (lf 128104447385737) (lf 138551351017536) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698602707) (lf 7674737324360576057356) (lf 14698602707) (lf 14698602707)) (lf 62129856946281) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p25043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x232e0a8883d1c120cc470a871709e6394c4654e15866222246308e2d1c2a2212727ce531c4a13b43ce811d115138be41e81511c1238ac4344e2582a238942854e2d855a368a705c3af07e521ce2608bc890bb01d419b81478162051a41ece2f10d10cc61988877107a2174439884890bb2f2441e833102a221725e4c15100ea052472a487382a201d40ad8851066e051c058843710e52176152885d0189296e24c879c90bb00940118011003202a452d483d8662054443b88691c5a058c72f88491077029406243318662393c4344331907a0cc40a88bc906d60ccc7058e5b10760da442e8865109a0c2410688589cb7054c4244e0b866205445e48de386d609f40624bc98662318415382a5107a394c44288490dd62234259883f887221ca41ece6110a120ee19a8e0a8663393c19888688f3b01d40398e5b179203f465843318e4e1c7c3748e6102a201d40398851111a220444281311ca60cc4334862f09de1b2c41d883f107a20d4418879d1cc604846f1884d10ca0b74732c0d10569398e16486910d1e16dc42c830905ea213443280f305693986727815100ea052425a8e6110e621a419b8727028e22140528439109139860a88e4f1c7e21a272fc0751caf09e413a81469c7f01d471f4e4f82a2393c63086f11cae38244464e579cae2142727c6e91cae393c0a8807500e621447048149093e22343348e5d064e1b2c424883b02be0a3c41e884d0f4a0484164834e9cbb01d40a880a5028e09d40624e5b81de03cc5f84e59907a20ea72bce4f0692054403a8073024e047449d4e4f9c9e13bc63087071101393e7278e5590a2394e03a8e51826204a46594e4f82a201d4704814909de3184378888c9c9b0aac32f4e4b889e04cc06a4e4984fa0daa723c40d06ed38ce719807a9c8b1d5c3d8c82f0f61390e1a1824e9c8319146eb4e3f866e0dac13c81469c7b00e471a80789c7716246e44e3981620fe42144e3780f638d61bb8e338ea61e8c3dc4e318f7e207c3ac47ab8f561eb441c4e2f82a201d4012802300220064716814909760d140a38a5b10ee058c4244e2d90a2057443b4e2b90a20564424478b904e1e2a3cdc83d0f3538a60ea824f04ea0812713c341049d3896246893b909a24ec4284e2380ea01cc5ed8133178d388643488850dee223270fc1d70ab9387619a89429c3714a43154e19855637aa4b0c5850cbd250e0ea824e922b189c35d4911868617da485c90b1286258438789109217245470c870b12153866386870f128536660f582731b321dca70bc64d04d5381e0808c688f230cfc703473d8e7a1e4270ac8690e1a2202707c66f0dbd24ee0aa8868921324ec37b8908985301d40398e0f02622efc0778c289bcf12340bb8de69c270c1c14d8e118c9a09a26f3c07500e6379a707c075187204cc60e4e0d91121c0c434477990361de2705c36b04ee093a704c075096e0522703c0751c0b19ec1634e0388da03446134e018f52209641388249bc701d46f14dff8ef2206c4144dfd853609a26fdc07319a6088c5e94df98f12208a0a5c345028d05260a4827d029537de31286b6903b0d1440e4c23984603dc6324c9f8566327a6fac64d0d7537ce39e87aa9bc70ccc15f481d80ea02c46f148059036201239fc6470542197a30ec73f103a18726f8c5110ab91e9e3d38789906a1e226f7c67b0dc51e4e39f879304e537b63d48777904e1dda3ffc83d0ffd37ae320865e9033206c40c4de981fa30726f3c30d0241251e328826a869b1e941a64915922a1c444a34de581ee03bc61b4de38976053a6f0c67b0c5525b610f822117ed25a64b4896d0de224526c1c67b1b05377e686822717bd37763ff883d0ee5094e33786e084a3094413d82529bb7028c0634dd98152031a530ca4714c216d452f4dd787f2104a360c45701c91af6360861f0d792dc633a82c496df02a429fc3f9084d14e63218a5c86db076c28a855a819714e4310853e8187032c13c80c286d30db413a836896472c8c5b786f116e1375638f8dd386721b8a6e8c073046a0f1c0208084901b20343d9c81f0f65373e15182091b9b09ec1b24dcb854e19921c6c36f0719372615586648417082c13e86e4882f0a8c15481828823104431184169b8f187c313840e94c702ac6c2420b884e189c36f4207840e09dc1054a5d8556198a52dc0a5014612fc1db802c94b3296c52c8a5d085e298a6e2c2ad0cc9370e156866294b7295452d843114ad295621a843b14a93706321865c9b7f02c425d83451b7b109c31386e29b0f01cc6c3477b905a1dea6ddc51d006a0de26dcc07b0e731d3439c87b306f136de28e85bc9b6b1d3c6d9c8110fc91e0e292803b06f11cee39d87829b630efc01580231b5f16741dd41a180760de40d08dad8f6e1dc63f987709b5711643154da98b3a175a3bec82f0ef9362e6c5877c9b4f11741dd4da5808e016a6d1c6410cc1368615582029b3f0aa41024d9d854a0daa3ddc82d0f75366e13987871b3320f43c94d97809602326cac1ff00d5364e1df83f09b231d246c7c82d0ea9363605f82808ebf20b43af4d8b905e1d5a6c4c80f0fe61d426c3c3c1010936160eb82809b070cfc1634d81867e19ec1614d7f834e06dc0164d7d8be635ee0ef855e9af3075c2ad4d778ac6143c2934d758152109a6b9c28505960d3a6b8c50f0a8935be0d181b10059) (q (ReplayFast.packedGroup 6 0x3c1612488329e07146c2eb4f018ca6247277fc44908e936360608d8c9dfb108c05a4edf88923b7a77dc7b91df31d4c03c4ef786ee3bd63dd87ae9de7148c1bc47f183320de23e0c4ab0fe21f02778c1ff00cd3bbe02880689ddb1b4c25e4eeb850202ae05580af00593ba66c7808a9dcf04f407482c11cea189c30f8413093502460488d8b04253b960c482129dc718a429e4ee18a9e0e2276fc4c908e93b762cc87949db7084c3c287ce9db30ed42fa4835831a20d276bc24904253b5601c8e469da7062c0164e3f88ba38fa768c44d0e69150e2a183809d9f011402c4e4b806201e26b9c03906ed295620d8810908f011404548358a56152c28c4833808a0232417c67b067e0b02416c1331c96207e003808a9037153c1c6481180960dfa3fec0450e921fee6c7808c8fef023400482128fe710641bf47eb87920f8a3d6c44114a91e8e1908d728f431eb43d042998f460a623c2c7a30f091d9e3d187668eb71e8c3ad4795905e1e52006c82f00191dae3fb876a8fbb206c3fe4095906a02523edc83510651f3641a87fa8ed320d43b447cb8fe6211a3e4c8110fb91cde40f87368f8f207c3ed47bf903e1efa39ac82d0e691cce41687328f8b20b43f543a78f960e9a3ccc7c9074d1e563e383a68ebb1f341d347358f8a0e9a14cc799053109ce3ca8272812b1d7404a400d8e6a003239bc73700191cce399800c9d9b01d40a44d9787aa365a4b4c32f12d138562008e1492c30aac4b046c180ea1b02073c07501cd038e03a80e281d301d407440eb80ea03aa1c7c36f071d0e261b7838881cb01d4072440586e21012043c073010d02260398088810301cc040438b86de0e2a28cc3730a3102160398084810701cc04145398b0a14e2765c40709291fc640887f09d931ec43a14ce988aa33a2763c65714613b1620d83a706fe1f1c41787bc90271fcc40945ef8d8a17ba761c039045a14946dc4ec18e861d5c02c808b016e049c0be4ebf809a013c1404e5580e60f1472a4ebd8526366275dc45109e212fa6eecddd03d53ae61bc880d0b7939c603983c5022a39c23a3c43300b101c63d1874680df01bc00780709d6f0ef427c83f29d6b1a3423b4eb3808e2f320e5c1fd0501070e0e58015038533be32486be99d3114c31541218242261a100c201050132fe00b83ba8f2f09cc3d687968ec320bc3b04c9b997e03e407f8c9a997f33bc0788cbe99770a8c1b14bcb99762f5c5e580f317f532ee67480ef01fa32ea674cce901ee3262758c7430e9720bc3a54eaf8366081a756c37107751f963f288110f693aae22884949d5319e43714ea78d1a16fa64ec36913f52f663a5882f0e862f3605e8058978f2f1c07d80f101fe2f325e3cbd9020203e45e34bd997b203d464e4ea5940227e437a89fc828f0d040a3482787820fca401c82710053a8e5dd810118f13a860c0817d054a0d9274fc4f70da61cb274ec3f90c553a6e15280669d33036400582169d2f00740e24e95803a07023b6c7f70ed93a4e01c851d1b713a4626f84749d1f11d4746c7e10fa5202e405882f0fa5396e01c8e5b00f53a2e1b1827d018d3a262068e3c9d0f09f41b14e6789da399a742c2ad0501378e2288de28edf1e8c3b74e838b4a168c3154e81877a13ec1f74e7f878239f627a83f29c7f13dc71f4e7b8dba130273cc03f018207ec0384e778da617e273ac675058139ce1b9862a9ce300f40414e6f854a0d8a736c4cd08ed39ae27f83f29cd30ef427d83f29ccf0ef41f94e6389e60fca3a9c7a30ea531ce1e58c728fc320bc3f04e6188a2130272fc4510da613bc2604e5d8c961ae272dc7530f461f641f44e55822a020a554c03100f52a9e55383831551394e2a785f69c9f00c402d476590221d9271fc6d309811a6e34d86a70c55356e1ac83610501355e36987289aa7134c6a984d109b6358a6a9c4d31aae13246ad44d389a6139426e8d529c5f36141c64e2b80d601a415480c49c4b07446b84e2189c60fa2407c7f3101d032615480c89c2b02b42134def867e37ba4b7c2ab041125a633486ed0bd21b2248ec29f04d124664b4896f12321bac48e496f8dee1c0c4b74e0d80b21d563aa882d0e81382613c8275029d379e70688849bc713c424c4bc9808a296e03d874b105e1d0c02c47cf8f9e0e9a466c03911970f84463c377111b1ec43e948738072217603d83e110931d4c3d187d8907b0cf415f479d86720d923a2c81f0e890cc612781df0be90c3619888890f3a20f40a8830d10ba0da23cec79d107a0544446884910bb21cc41e81510e3221745e4488d90e60cc41db83af14b622ea439c33111121e7441e81510e4a212671f88508f3b20f40a88e5310e621340ab81530f3a21dc42484ef054a378a439ce53107a0cc4439815110ba2224186871906d121ce41e83311bce222242ec3b70982217425e483f905e202a41ec83d10e620fc0a88075076e052425e80b11cbe21dc4348163018a212241fc33111122234439807502a2052425a8e5f107a231c6308721110a20fc42448c78dd2368c710488d9cba21ce41e833102a201d40398873118e223448c8e4f118522366308331111a1bdc71588851c5a2222463c87318c220f41db84c11ca6231c46186fd119921ce41e83b710e6054403a8073179224ec277811c8f4f1e9c12d483d9c5e0cc40a8883d1c12232c44487171c49) (ReplayFast.packedGroup 6 0x11dc77c87e8a0fb0e441f7507b88ba107404d8404a0f30efc83bc4f307d91f8e3f190758f660dd2839c6ab0ba93e6e22884ef1f354026804807ca0e30f34647506f87823cfa7a7c0531e9d3ee60878fb8a0db20b43a4506b814a12fa1f3c4e507cd41a622884bca0cf03d4416506586de0eea831c045079e211c3aa9032a0c303bc7f2505f815210a24c9c99b132210c44c9505d808a0f3c7d5cfab00b1416e0078f5694b701140188a5aa0b3266c21d8994a0af0f2482ac4e707c1414e01381c6a0a313641f0504f9eae019a826c2cd13b1412e1ea8810a093131c823c3cf07c141160998846a08712dc1a286e4a0830f1408c8088a07f109c52c503d83160ec41db803f009e00b253ec9df13f60b2c4f54a7b85ca0bac16c8af694f329ec5a28a79059629f25a2ca7b059e0b545684ac7968a2b2c2b48ac6a0770f2c56ac4d107c12b3e12785f694f729ec56782e115a92fae113822517d540e660c8bf695af40e456e8ad305962b5a81cd03915aa0b5c568503985a20b8c5675037814a053a053c0a7014600b281ac88d07c140ce01a8058a06300e403d502f879e0232706c3cf008a3834046502d822e1ab424b482d8ebe363c1ec882ca05714741bc50298a5233a27a0c0391e81409e0258fd0a04b02b401650238aaa0e3a68cc65304d5340e117822d1a05306668c82291a192f9e5f3852518314086352864f092d37b619181cf1bd9407e1e7808ea03b134480dc3cb07cd40661e783e2a02f22341f15015876a0eac2e94f718c6a3dc239ec73d1071205e4128816a0271e6c4184b458aea15ac5a24e37807238da5afc04500b52d3e07a807c969b014c1c64a5994b21eb421bcb4d086e10cc5a94b4d969e10f45af47ad887e1eb421c8b4ca02315e46f84b3fa022404c59f8573168d404e2b88575168140465648acb0ade2b12807c597079a1cd2806c127097d402e40f80d4a01336d423a4f7d9efa1f4a803c40d08e5401622483cb0f29400e3a6874b0f661f4c1bb83e1080e131c24b5001879e211a24ec04b0701125e24b83ab09393ffe1e080829ffb136c1f04fed8e96363c7f68078815f02bc05280689ff700e47d64d9f80d201ac0ea8d9e9ff336cc23d4ff782161b027fac45d027e12fa23cc7e508f13fce1c983ee9fe310347f7c3770fca11d2773cee701c93fb6000808a9fd7166410b4fe9808e0dfa465c4db081a232a7f3c0f71fcb00e403c4ded851a37b252ec6e50dbe09d430f86608bbb162452e45d58baa0eb42ee4dd58cde12cc6ea4fe388ba039a0ecc02d03b20a026f6c1f11bda0d4a338c6710ce60eea197c32f0d913f86007801d03913f7e1ca805110353f761e2811509293f6e33486c89fb31bc419383509faf187c31184b3084e09f43714fd5862224727e9c64d12393f461e783e31f4a02327e7c59d0bb13f3633786e29f970efc1f64e6d889239b27e4c133089e1dc40454fc788a20eea7e2c037045a01ea7e1c3cd0c0e0f8a7e0c5430c0e3efe7cc87ea9f7b1de43c6477583d61dd42934fbb876a175a7dcc45709291f366bb87758f9a1dd27dbc3b509293ed632c8e01069d3ece2778eec9f633e941f04faf80623eb607e80789d673acc7d5cf9d07c13dae22b80e89dd33ba43a04edf9dbe11247b54fa98d5213f424c83b50ba53e9e31485a69f470f3c7d183e09f4b1d6c3ec4fa38fa2363c4234fa189c60f827cfc7d107bd3e7603887d884e7003404a82729b4b36941c04f9b8d52124a7ccc7bf0fa93e5e42480789f2b203c3eb83e29f271fac7c8c84900f53e3e22687949b4b159c6d24f8d853e03127c5c0351c8d3e262ce85f88ee31d6c3e7419f86f21edc3dc877100e2067c004805a9ee710347b942c38cea0b0a7c3c03b1f0936b66d6819e9f0b103474887e506ed3e0e01d852506f53e062cc87349eff012c1ea808a9efb1f847484f7b89aa04c41ec804b083612ac3fa8f798eb63d327bbc6d30be93dd62cc82129e8f03a47a380e49ee70ddc3f28efe9ee30a2c32c4f6f8492365a370c499092a192c338862a867f19ec19f86e09edb1f6c3474f6b9b660e9a7b4ceff1e9a1d6c3f44f67885e0dfa748c40d1d213d960ed8515032108060fc82009ec70f5c39a4f618e7201fa7afc0fd1d113d7620084289dff133c77f441f883e10127adc41d08093d660d6802c8a870f4c2a14bd9808a2f627abc01d038d3d566c5808e9ea710842024daf86de36ba7a8c7411b1e3d327a7c05505013d361ec813101153d2e0458d9100f13d262ce8da780ea369a7a3c33d1ce93d160f48da49e87089c7494f418e7201e279fc03d0105163e2a7858e9e7b0f1c11a804101113c863238f209de300fc7784f3b8c8e09a279cc4fd09313cde2918db89e6b1d5c3a5807a9e6716842cf862a9e630f0c2eb4f2f8ca209b2796c381048615042fb4f2b843e3b5a794c7bf0fc53c9e20d837e9daf166c0c48ed69e4b33a431585a10775394e2ce8e529e4706342a685189e430a843304f1f804e071278ec2a104d13ac61c08e311b2d393e5548eb11c9d3c6e10d807a9d9300c40f48ef31d92393a78cc45f0c553c5e40087cd0a4d3c561e185d31d5b1abc34e8ce91d5a18aa789c33b1ce93c46351862a9e1f0f0c3fbc6a90ba51d463a887490e76363c3fb4f0d8e9201fa373c33f0cf61b9a70dc52f1c353c2e288855a9e131c5435d4f0787b6))) (q (ReplayFast.packedGroup 6 0x43428cdc1f90aa216420e5c1f70395466604b80eaa32f3d8c3e85195901e1702255c12b089e12aa8c9c10f08ae039a299c5330c5537a619b83629bcb37946f48c269eb306fc7ac4f1f80263c7a6dacdb500fd464622680f708ed463e1b7839d10dd46361d583b50bb130ce61b810118650f9e1e6860907cd38d671a807ea3171ad42ea4f919f220f8a67fc4cb09c233fa8c4c523031236b2792c3c31e493bfe07e8efea30f0f0c2e983b5092546161e48da5808e36928c1c59d1ced46068a6905099af087c66b4f63889e1cd26b1c4490b363d8a660c44d0892330206bc44f0256035a543c3cd18bd2a0626c84eb1ac529962068e368953299454084a9150d45fe0fd8066a2fb0efc2eb4f1988c23c6280dc4d9203545ee1e588caa2f30ed42ed5177879a44aa8bac657088945ce3c287d8a2e3005c01581c0a2df097c0e1516d8c3e189429d516b823a0c528b4c0b10501459e18b80db063d45963558fcca2c7148c2dd516187861ad408b8de28bdf0f5c2f7515f807245343f5515d8a02060288ed11d0fa1456e1bc8fd9911a448a6d6c03b1b5933ae3788cea9f930f647e44f799c1e3f627aac2491ea90d463818350968b0f547bc4a7b94f62d128acc3c91f413ea61e18fa8a2af00d45e64df9851637e28aac3c11cd542ae22690aa8423370410851038dfe440a52ac3d514a92d3e1178b4e8f5b02dc3d6515380763bca89ac0331de53bf60298efca2230f1c89a50a18ac64442481c28b120519b601f90a0893b0f5424e432b865619b2816c4fd205938fe09f8e3e9c4b159c71250d3878a434a716c7211c59346614f8d189fab19347ea48358b4620d24b0c64312c128ee51c8a010e0628ea8a8d14d07c5439e1e190e6a29f09a40e1514d911a0de28a5c24902623d528a4c3971b2523361e784e51199451e27a9126a28b086c28d85daa2871f4c8a0c4e7208d44e635a91389fd71cec7f545bb86f222347e1446788ce16ea89fc5e90959244648885f49d030e4c7404d798a2215ec6bc513d807244ee1e788caa12318348484ecb9ae63b2c7f25033808e40ca843c3c9210d44e622b8111093544de08482b7027a038a89ac237010944ce2ce85f6a2630ab4330512f847236a2896d0a705013ff61e78ffca25700e4465507f807a41fa894c523135d1d1e3a3837ea24f0efc1f94ec1808a3b02892c47f0775448e1e584cb07c141461e590509ce70dc47394f51808a3d445e64a1b846a176a21cc97d0872286a890c6450cb9447e1e6860307c5447622483d10e69446e2fb85fb068a169425b86e2a0ab1f5482a5119808e3c9a7dcc3c51f7136b66d68378a22f0f3c7d051158c1a1faa789c2ff1e25121624284109bf3240c6fc8f7081130f1c0444ed386de01547694f2787a23c9a889c5370786105287fc0a901893f663728def06720c6a2f8c5f1077533ae33490ff1fb1327e03a8c9e993332640998cea8d2319ac3484bcb8c6e19ac2d9868e978f2f1c5e5511183a6179c6b8510f8c6215cc886c2950cb1442e1dc833104a1053e058814ea213308407b8bb4a20f1c346304fb5851a15d431a870d1f69441619d824ea20718bc2ba8658a20318ec12d4351852218bc168866b06a243fe3d5868e920718d412c42678c9a099a47fc723054e368a477c11721f11dee320865c86ab1c1c1aa4215867617e2108c02300223c846e481c681b323fc47782e31205002e3bd875f042a08441d2800b01b13d561ed8f551dad43f64508575116d43ee24d851b080e0dea87cc6ad093119b633686caa1ef0a7432881b504d543d628d8f40a1e715c47a050f18722206a876c64721d943be19b8366a1db0a8433150eb8542191c133475d87aa1d72874c21f10b93f4e03a8073023605d47e98122a1cf1ad42ec50e5844e01fa7e9c3b7075e0a7c08b82691fa6194c24950e386de0dc482f50e190f221dc01650df854e1c743ce4e8b854a05cc74540af80d602bc10050dd9b8a372403747f58eb61fd286dce3b1b8a019a86cc30906d1435e01f825f03f6070286ac03d2145434e08c90c4a1a3043c04450cf89b60f92866c6b30c55432e22c84bca08b0f6482250c580824312864c4e307c9431e0208231010943161188088a163011c85887eaa1870a7c13250c180a201aa85fc04b0a853a367468476a17b0ecc0164049809204b40454ee98c8e247202ccee900b13a5e0078e96a17700741b6838c9e8b00cc7a248158f0a205285cc393216f01441c650b58a221562859c3cf008a0f8c858cf9d00b542be01e8d86a15b09244e750ab856603e406c50a9878a043c79f50a7812e04ec07250a5853a0992851c113010142860fa818b0381427e6da807ca13b14d4296862a9f770eac7dd509b86521e5a84cc29f018d369601a87d30fa21f543d887bb0e8a36941bc5097879a180c1f2481187aa204284ac4e7017a4172849c59d07863f1c75483baa123405c8154f2d8a620f1c11a8da88ebb012c6c787bb1e5a02321d3c599044a0acc1d3875d0eca1cec06c800b1fd5423e1e38237010d3de652a804b1ef21f0a846c44d01e60352845c3e5101616f2844c03506ed403627283e090231eec6c7804b1022022c20c900c9d9301147645087808e0e02765c0ed1d9542161c983f087df13b41f747e586ee1f9423950838a621752840c3c11fe541fe028839300d20e2c0548e2a9df3) (q (ReplayFast.packedGroup 6 0x21d24eec9e913ba0b5c5125297820e3cfa94ac86510c20b2c4345293843e485a801c571242d0186030805d00592a4e01c8f4100f603b48014a4d87463fba0adc03d0109055e01e911082a7055c0ad81531525055e5268157147d27664ec89e305ae27fa948c12901de45047f6c7d31fda1f4240fc81f0fa2445a3cac7e1079e138c079844d219211dc2d68794903f363c3af881ea51f088c905528d806a44ea945c73b0fae0f82944c3c31b5d1e9e14282cb0f4e1e8a54aca9505ae2a3a906c9e913ba0b2c4fc50ab93162624165898c811308dc0444fc58ebe42aa792c52f1e4936261168fc51b1248323dfc0ff0f7d4a1e398872d0cb61b5c140527b8a26156a91dc5030e5947de3a78db309be11ea404c80f0fae433a2a1d23b23ee00042a18808a05314bc81451dd853e47728c3ceb316ed422e1e1927a9e4f146c8c34ed189d618241f447ef852a07aa3dfc68d08f51d860008f268d7308842cc851f0c1a422a255ced10fbd04ae31386b881ab02a42154007883604ac255844f01e21fb43f787610f7e001c06a51638076458a942c4491fdd405e80b8782a50710345de4bdd97fa03c45ee4cc981fa33228b3c31f22ce0472688c21f0446344248ac6231229358e1f38d630fa1308e61180f50202309a940c0390f622d4a866c451078613bc866527f81fa320a93ec0eb01ca0424160527b8d6a4802866c6a91c691a8635090cc9503138c540527981d6048a5a1c4f3224d2b1e5638b47168615b456452779332263437d899ea2eb13748ba4ecb881a321a736c3bd1cda13b43a487af1d9549d63088c6c80b30f5402c508d87b6016240fc129103e4232446c88d22a549ce3df877e9a9335243048c6ca44348843d7527180a20e4c1c54b5386f2146c2ea4b5196a61bfc5a8526f87920f82003c0071e4d49b604d8412a4d703f4632521d881a31e287ac3c30baa463487a849881a7001c0694e6d89da48726dac039020236d43458e6ca4d3283421f8978a4cf0ed424d4f6780723d9a905c59b24154996345847aa1eb03b487a4eab89da3aaa664c0ef199133e622c84c4994733e407b8ca2a4c70e541c5488d911a411a5e6c7b900e22f320b0c15702c20162930c6970c55497e35a83c30bb549763ea900c98d703ec635525b82623dfa92ccf210cc2190c0e35257867217e292ac42f2095494e1de83f0a287089c01c807b0e96450a905c039241549468b3924f858e0c5a926c1271efd492e2448410a4931ecc3ea91409093445c4248ffaa48f365c2f3849ca48b03a4921c09b0c5548de1de9236a4830e441f8523f879e1f4c3e887d50e96363c3a28e4b108e054c767523d89ce21ca37ec6c31d4a1bdc37e8a22a477165c28e85ff1d7148e623183baa46f0e7c1f85185a30a1faa2dfc6890b7d48d62f688130fae447a919c5250b8136f62a78ee1169a17d44888dbc9c2f0c6c70b8314a4630f6439a522f896617d2916c65112390d1e09e8346a457006c1c545c38b860de2914cf4f08460e3a913d22318d9381e7038c84a44b149428e8c4880b3011402c4473889211ca911c101191548866c78f068b1f0e442c7521f8d1228ca90ec45110213d9e03d83cf00961d244398e370f763d9a90dc4f507e9084e3be82128b7f18042df4e5b89ca396a6dcc51b1b7148661c18a58a42f0f3c7c852159d863122909c185014a0602908c2e31371483e1cb9206a41b165c30185bca4170f6c12487518ea201ea904cf1901d5481e27f83f4918f231c1f150c1872a4302786c6d50bf5002e15980f500163c32902c74b0f623b2a901c3a907e538d601c84930932101c0768e34a403115c08884988e8f011c3a351ff877a13e41f651ef8ea647ba8fecec3173147ee7ef8d0ea02f180c1e6901698e731cc43951f98796134443951f78b2e17fc6db502b807240aa17cc33305f239d28fac11b092d2a6e2b98a9a8bdb0f342f651f3807242426d6c5231b5947c63d99152a3df089c03d4d95807e3652851c041214547b627884511cf547ae2f9858c8bdb165c2f6500f8c06317a7cfc4db201e180c1e68f9ea3d3136c206803b118e0f7a8f3c44907963b748f351978b32465a851c2312145479e3e99122a3cb08046c6806ea39f384c0e3501d881a136c80e87d3239e40128f1c71904a5478620d892aa3bf08f418f51dd9e0209a43268496a3b738541c751d9807e03048bf480d866a0d922e0c379101a17026eec3390dc902ee71281d1017637728d0c599044a46828ebc8cb1a393fe67fc87b48cfb19f41624eb389ce00d41e48eb2a3ab155c1c740d781e20acc06b50338fa61ec484487d50e8a1f443dd83c91fd210cc81951d3806a47461e488ca8b7f165c2df51cf874a1ec43f085af86ea16bc23951cd8db21a028e5c02703913c5e2878f170a89129e2538794a3931ec484451c78316071a8e2c0030ebe42328e1c0c500cd403e226900ea383104452c45c38f6e203c2e151bf881a315a8dec3df0fa61ec43c18c3c812f025c0164c73879231ca8ddc4e31a6146e601d88caa36f046411d50558f6641528dac88d22a546ce0fd81f5050146c63c187b30faa415a8d7c0a50501150e3dd8542a35b1e0c1e49016a3571e0c3db873b0b32088477251a9911a1e0a8d3c7831765469630686031a81468e01381c0a3431a242df519f889a03cc23a519d814a025c36050d1878a) (ReplayFast.packedGroup 6 0x12c3698adb8bf217d412185411d612b661e792b88bdb180c2f64aad84362a4a555c0391f252a960288d9494a314a4792481b831a155495647f18d52463479c46b787c63e747674591806a1d143d987f116bd14fe1e48faa896b0e5c1f844a99222093a222c54f1b5e0fae2fa89111d5108be10d8e368417103407e91f71ff5076601882271791035625a853e80f31a1c3468c6c80bb0ef456c81d907d613d427f820b077e0f041d683ab07520ebc06a822f03aa017452981d5098e01e41a1c27d049d01e670e81d5088a03b40ea834300f2081457881d501da0d0c2158411048612a45568039044e34d476592851a7512a6076803904360c4c03f8aa515c101e612181ff21ba2ba401c8e1f0c42189435b8aa515c201e2222ce2702f501760ea80bf018205d40bc816f00ba0d0c127833b01ce11140ff82510bea294470f8d6f0c520272117c41100de05d40bc822f095238b479091de895312a40ef859101962cfc6248c93045a489411e8ae48953093c222c23d155508be03780c1017e0054121803f24b201ac0278445045e0d0e1a18280888b00e42548ae11e3508be0bc80b7098e00e455284a9061e071c28d83790f5e1ed411787c916662cbc3798444895300e474b851b06f21ebc501822f9b1e10346cb8c7081ab104412186bd15b601bc00a881b018205d40bc816f01aa039457384a9007e496411744a98482099456f840d184612a46414ae7818202fc1a186e51bde1b8c30f8281123a198411f866d233629e40658b3f18d12b6e0ea8e4315b508be5529227045d2b6e56d81d50d7a2bcc5738aa5244d2bce86e8af18afe2ba62fa825095cf1af4121822f1c862a92117c03915c201fc636822f1a892b8601c87490e9a363c3d98377081a365c6a74aa5954e2a9458b4ad983b20fac1de83c108224a0c5014aad95be2b9c2188ae0938b271c4e585b31389294619d8aab06360c540ff864d1bee387a0ecca5104160efc1de824303b2348c6cb87570f623b2c6b941d994a20fd410583bd155a347401c83ab07520ebc2068d730f721ecc3a990e503b2347c22483d90b321e620ecc0ed01ee076409f8cac83b312fc260817d06860762556c3bd07ea0e5c5288ad91559076605f80c100be018c7ae81d895b33b543d78d8f0486365a556c2431a6640ac3d78d8f1b2d2a3e21486290ab9294e13a824e94a30f045da4a4588224a0c0658be71659206e009801b00d509966818c18802b007400a806a84ab0cd41a0818284170e4c1fa82652172077c1c9805107160efc1de84ff09ea2a3c034803f041605dc19a881a841742e41c98051071613fc27a820b07820ef41df81df04ca2a3c034803f148a095406590dd15b22ab45748a510822294a528c4110ade2cb421f8a5095d310445a38b41166216d47654ad995b22d2c5a386fb16292b6656c86f70e1a2d2256ccb170de62c4a556cc49183608b46b54a53965e10fc5294aa58be62a945914a4580a20e4c034803f04ca086c13e827506820cec522817a951f086c0608175151e36346ba83430676188c31386610d6e0c6c1348a7918da28ee5538a3a954b17cc5524aa7954e2c8c2f992b0954f1bcc37d86ed164d09961c9805107160efc1de83a9075e09946ca803f1cf201a403580bf1c5e0cd41a1833b07ea13fc0ba84f521ba38546ba8d6f005a188c31381a50d6e0c7c53c8ae918da2b64556426584ca0f041df823c903705c440d4aa58e0e2dd22f9c70d0dee1c0c5b94265872609942f9827d04ea0cd41a0833b154a29161c9805107160efc1de83c1075601a40c1801309fe13d407584270246188c313826b254517ce13283bd08220e4c85c8aa707ea13fc12a90dd1489082e2f9820a84ab077c2a78254948b2b9c56f843f14892a9e1c98aa582ea0fd2132d0b903be0e4c028838b154e2a9409382651b1a206e028806f02f60a8c12a881b04092b6e151880c84cb0ef41df8275066a0d0c19d8aab04ca06040bd8a7909fe13d46ba8c6d0d7a188c3308aad15d22b6637986fb15b52ab656c8af10de22bca553c3ab154e0d0419d80e6954f42e40ef824e954b42e42a0839300a20e2c55283f509ea2a9c555c27506ae0cec70b4aa7829e2a9a552d0b90726077c128824f1c4e17cc13a833506762aac5529207155a099453c86fb18d92f9e7d68be69df700e477d837a9f5b14742918be89ed3382420b4eff878e4a5a3f4ceff01fa3da43f480010ea63eb295cc4d107c23e6452a4f398d523ce295bd18d093108666c58218a56b08dc82052b385ae37e2862c13f1fed3e6e7c58bcd806a01145e64b69846e2ca63558fce8f830434862451587863e6a0edc1db0a2a15723c7c1291efd1dae1ec841b0f82412a081c25b02061dac3c74727854e190c3938660951f05e415290fe94f70a2412e4a7994f229ec5478a89059a2a2a547c2df05a62a3a590cb2116522c7437d8b6896531be43888b2896431c3438586f316414ac637589fea55f1bf451352ad8b3e1462955c2272415352663686111a9138e62288eed1c72397a61dcc3b190a03f45e04f57807e3d5c03652a989620eea953c03f038a0a748d98ebf012d3a661e186a91f9d1e1620080ad01391d9e3b387851d313efe7df9086a54b0ce41998680a5471adc18b4833879e20ca950c7bb09394a7e7d28f6ea53b044c847529b8b3a0f0c7e352998836)))) (q (q (ReplayFast.packedGroup 6 0xc14183829f1f1a0d5c4a390f7037e2a8c55a805f15412ad624b865108260dc422983fd09320ebc7ac4aa388220b741828ffb060e1f6c62b4aa19d7e01aa516ca2d1461133e67084cf19bd279e1b983b313cd0dee01c8e3306f529fe1b883a90932105250ac6811ce526de37589b693cf0ea42ec853c939303cc61849c597e220de10f8d0890630ce438e836a8d2337943488bbc904719e46d54063a1320b7418180631a320a7c35b882301891ade01f88368d232ec40798bae88df332465140639ff611bc16e830313920b7418283070fb611bc03182dd060e281450786910b722854515469190621a44643446f8c8e0b7414f8aa10cc102061e786b680c7018c16e8303060a0c1c14f80811f6e11ba040c06310621a4416e8303060e271469a4063a1323fec4f388310d220b74181830500c6020469a822717e1285621d8a1493cf0b7418283070fb511be53f846f13ce2bba237c47108de2baa550c35f0189279e2368aec9393270c4e4843b1381269e1dc90bc907300f482048319ff6426416e8305060e125c68c8303007e20c441bc1f51f5920c616e8f8d10470d5c6c647db9e6a3ce23d0cc8b01ee2f123cdc3af0772176a34ad02b22f21302348c2dd060e0c0c2ea42dd853e3db416e90c303ea031a16ece1305b917a621d888685bb0a7c79d869505ba3d344f6829f1eda09ec1b181791e9a10ec4f442dd8d2a0a7c7b6827b06c605e42f483650dd205b43d084710c720b743358691106e20c4412879b04d219443ed882308762a8c8878ab690470a7c7b6827b06c605b44d347db865239923d0c29f1eda09ec1b18179144a418434acf0114320a7c7b6827b06c605e47808a130bd20a7c7b6827b06ca1ba41b1816d1e9a3c042378695156a2c2c19480d105ba19ac15a87a1107209a431686908d2b17a4237829f1eda09ec1b286e906c605b47a68f010c5e1a543ed85730aea09a43288b568fb71ba4237862f221a208c3ed89e70d230b74348469595422af419480d105ba19ac34a86908bd33ba47b6829f04f60d8c0b981791e0243944ca432f8bd20cba872d0e5132143764ce899f0dd6266a82cc58321d93db67b68f0121ba0da40bc817313223c8482c50e58876266a86ec29f1ab60312267c4cf09963372864c3c70ba53db614f8fb71e02384c79a80ed23ba315a79ac0ed1eda3cd2830c43b146d40ae1d584c0a02731b463384d718c5002e111800a9ff70a7c7db4fdd9fba22da7f8c05523a93f76455843b115d22b645588b7086222b27dbc17901893eb60c581c499db191c8a790ea9847308c7d68bb6997b272416c89ec99430eb493342db930e262c16d899c97bb2f744f782d913952f7617882dd13752f466508bdd17a132866768cbd01f63282676c0f501de33b27d7cfaf19da32f40798d469f5f3ebc65080f919ed3ebe07f80f1198d156e769855a945b15b45164a2f8ad628ba7d6cc23175e03e45de4faba4462f127cec47108de24b27b6c47108de284a7aec33305813d3614f833304d2187c1604f399e6a265423589909e6b267450c846d14492a161c184289507147462d4a7f95062a142358a7e8fe71fcc7fa4f258fd63e648254f1ba36a40ea77ac031247d2bce0188af29d2f00e474b4ed5807644ea3f6c13108920f3c27187570fa61fb4047913f21913ac689d800116e53a5e07e8a4c9cdb137434391909c5f012c7e04e1f80723cd47a64e1787aa412c5708419076a3bb26fbc4511cd91ce601a873915512b6e02583d515b5377e32e8dc10c82174a3cac3cf0252022c3ab8d8f0fa21e52251c3cf0f5e1ecc6c787bb0faa3dfc82584a307c1099e0d782669b13144429d4d758c6215bc32c46778cee1b7a526c40d149a232a5ecc3c308a21aa428a8499080e2f626b5c3ad1f6d18d631a8f711eda208a6a7cd4f1e661a8c29785d49a9f175c2ec852f0a5249826a2cd091a6607a45cf4d0394aa3bd43c1400787a2001a67fc03b1fe12c161b7839e8fc72c141658b1e8c5318a4312846288f710343f1847a8a2f00ec91941918056064431486250a2e48e2665c1310252332a30ac6150cb1333e2bf8e1e98d3177c6bd442b9c2a00b41c380b30855306663682b3199d209e279882695eb092457a481f879e207a569ce3d0e962b4c60c4c1b9efe3e949374c198fa649ba5ecc0ed1c792f2e0a0814323652f262fc85f503be1572592c0ef16492dd60009090964b20b43a490608a7f011c29f4b2390222b9e1da875c95bb14946c44ad395ce1d22568c3fd07f603a23a1cb5f0e860ba63d8913485c30b8417482f105d62bfa174c2e115ba0bbc56842e185ca0ba41708ad28c2b205c30a4b218e0e0b441a787ab17951a5680982b484cf0a7413346938d26186434a4af785da0b6c57b4afb869e38047b8496d92da377a553c2cd05ce0b7c57d45f396422a9c59185f316492dce8288fa51e992da67a68fa520352a9e3618aa696970f0c79c47ad89c633fa1a8c32106a110de3d6843695d313c4574481b8a5a206a53dc63f14f50fbe1de83ee96930f1c5b44b47828647b25a0c2952205035605880d4815b02b47ae46e1876a1b82593c67707752c5e0838ffe962b0f0425a4b138252137c206844d1d223fbc8e287de95e72f647d7476b87961f4456a444f8266113c268876a95e320bc2614ae988a23f72573c7bb24a92b962518c6695c3) (q (ReplayFast.packedGroup 6 0x43828eacd8f0f76491a70fc04b1c3d23562b4856b11a9456e0eb855ea21f21fc2f2888ea1b714c411c50758752005c042501f859631b246dc2cd0596236a7dec3a9002e021418480829c97218c165886685bb0b743b981ea95a72b4c7f24e498a6236a26c8c561073221ba65fc36f073621ba646cd91155131962cb92251d7124d60898ffe925b24b44958934986f005c00f90da92570dc41b78441086a225482f892a8bd317a487041a9835206e40164bb184f239225d7c05124c52e16124901e952b183c3048d4295232a5416582e315212cce03a8457251104ae311812a965f10442024b2b89c24992003c4d5000d2c461df8e6a961f00d48ad4adf813642723a9c27704d219b20dbc13b233100462e5801107e606da2e2c449099a1f9212dc61118c100462e585c5098e005c00883bb088e32fc0178683221e315a0dbc1b7007e14c41d041b7836e1d4c12d8adf0e423ef204bcbb1012e03ec07f8bbc94f329e46284adf8b8a14c43a981b70b96282c4d585751bbe2832560c7ed1be217d23a9c53118b5096e29885cb04b61d4c1f68c7c8ea7096c65f802f0a62146c8ea8c8506f23f6464646cb8e463c7212dccbf037e14c42e285cb0b9a10443658ddf11fe1aac12d83ed18c6487456f8b0105be2c3a12dc5c50a62172c3658ddf0d562ebc47f8cbf082206fc01f8041005e173428d83790f721ecc3a987d504b631945c28bbd162213442738e4b1f86320c61b8c231c7e322212dc40d15be2c045978b2b16662c3c265832705be096a365ccbf082206dc2e58ac70a820fb436590751581475600b80110b8a172c1dd867108b2427283ac03f197e00bc00885cb0a360de43d787b30f761f542068b851f86421c81d8c8918e2320c83a8daf1663116c84e46cb88221b2a560cb3115811b2e365921d16632cbc2ba8b309f7b26ac7de8a0a997f14b432485cb19d200442e28cbe9f7b15d45064d81a4d2280a5d7c66f037e010400b80110a5a17142e585cd0c92146c84e8fbd0776117c6c08ef919d237bc35d831501da00fc020802f0a363d041bc87af1b1e2ddc5df9045175d360635586a90e32048c6c08a7918463d045db50ef84f6157448850758022003c1c583ff1b5d3ef641183ba9dd30db478581c68d972b2c560843b1585096e37d8285069e1ea43d2878b1cb2096c30c86ca83c301440f0855c9aef02a45424c339cae43ba5fdc1eb04e20d4a5d8cc3317612f5e33a86be8bc7337c26d8cdc80df07ec01f806f002a0a7c0e04097812e49ac2f18bfa812f30cc5eb404d80ea013404b4799a0ea1e62677c2a5066a3ba414080a909891eae3278dd68d27027c192879283df0a4c0f78fbd14f50c0612c83011aed0d56383834e861f16dc1aa87ab0d25029e2e68cee80c30aa40538061018d0b0e06d833d0585099e1878266a14b06bc85251c585460d928d7c1731cdd46ae2b7819d1bf1065e2ba81971bf1380614d830306c535d614883531c0235d28cdc451093146467a7838ea2f3191478e5101851244028a7c471184d426e04f909a82070344081513f8076231a6f4c29b06060d923face571bd11fb62fa81df0bf1178e07f8bb683b7076c2ae83730059178622483cf09c61fb480285e30bc2023c3fa84aca26b16742fa51258d2e174a887c40d0fc92d8e11985d48b8714742e14b6196c22d8c3818b1aa1f313f487c4fa99f522d2a886c35f1d3d3ea68148fa8a20701ec3a587d320750dee203837aa1ef1f4c10d9280829b09e413a814ca1cb17142e583baa1870a6c15181c68b7b166411085bca17b00d48a850998c96103a781c6970d4639ca72ec5770be9067e01a819e9b7319c472e47ef84f609d4104479f84363c0a3b6c0390d6a439c2e9821b1b710ad60e787ee82730ca415a81390eda1e7a588cae316060b7c588508f858e0c627bac59d077e377a477c45111dd2b9e22492309023117407247518f5e2b9c40840058b2e0f3c11382490ea200140008aa11ee92d6603c8b58a0c301441ca806ca05f0ffc25c8462a04b3dfc7d29114a00f0a8c0ea820290231ebc3d988110faa131c9374ffb883a0e3a7fcc45907752f661df852f1e9a17623acc4ef17b1164602285910eb240ba7f5c073007a10aa7dbc3bf1b51155e02a855707193a3e74783de9f5b1a347c5840d1ff13e3628d8f0e9d4f16641128ea68e8707a43a14f6d807203dc2268fee9e9b1a7c3154f3b8b3a140c73b850a9e7301040414f35864a366c676448b89164492795c7151f993c76153865e9df30ce47544eeb86823baa774c341235d33b631d82e304b10a861508cec9ccb0c446fa4e338606430a6f2c6471e3920f606d883c816702cc81243018fba1e32161c3010585362e33b8e0f0bb1346611b81190d6a4ada664c119211d07e61d284c9200d013e0fc804f009a47920fcc06900d607e46c6437b8a360dea3e7c487081d0f4e2cd83d30f9d145e2cb83db0f9d068611281890a4a16643c1851703421edc16b8fea9947087c9054b57849246aa585c249006e087c3a84aef8d1a11ea576c44909963be2575c56911052af61cb921a956f3cac6c58f068ffb1ff45544ab58782431a551c2cb1bf12a866c5902e93df278416589ee928f1394630432d87c63f4404090b10fa2073c1498d8f03d6022c3b982dd865a027c3c94063944628943758a2680bf42647fd806305ba) (ReplayFast.packedGroup 6 0x220c05786e906e60dbc43d858b0b66157c2ef8612839f221c44183a906de2d042ba88211cb2073c0f88057197e0fc40f6839e839f02bc374837306de09c40e781d10ee6217c43f888f1af6177c7ed41ed968220ac6f98829103215d43178295015e1ba41d483dd24060fc430a861709e6177c2d9887b0af2443c38f86e710d60d5443341998ac2215c00b801f00ae01ac2c1857d10f621fc31b85b303da06640cd885b10c60a340c990ea851b0c0c17d886b10ce0a341908b2083db1f340f6477386e60dbc0e781d110be35f443f41f1852a07c46ff8b4086ab0a3419082d106a91c9e1b991f683df0ce40f746e18c8622f2365c43b12551b1e2d091248d27045c87c468586e23fe215ac575056918fe27788ee8c730f1c50d462d85ce2bda30ec03906f114ae2958f228c030ab46ec4527854e20c2287c3bd1d55122632086ca88e30ce48f140af8d0602ba220c3d515c10fde13c922886cf0eb4370430987861fc2180c0f316250a1e2778e3883d7193c88940d186e60dbc66740b9911602be63083f7015e31842208962815f034415380af01720dcc1b7828723be0d9c13d8339066648e47398f2111fa24142af862d0c860b5c4948e3b03d50a1e06882a7015e02e4164886f123e38ec2be85831e421984316883103d7259c46c895f12ae23f42d9828703360c02068d25703d60344478863b1226241c48f8e3b0b0615842be88d1121a243c143819b03a216cc287877481a33c8492b40af8ace149c1d883a9015e12240bb849b06120344144c0b9111d03461ab82c902ee00a42448179076205c407282a7003e256c05a8281039a38144338f2100520ec407282891182229447980d1229d0a2601483b101ca180430e8471112a0a24462461d984e03444294601913e2244144c3290512027c6cd9100861305dc01480170752020c1d8817101ca131c611825c815f149c05c83b106e20dbc057827d06720cdc19981ef06ae253448288cf0982191c21688fd127e0b5c57240af8a4e02bc83a8c6106120ecc1d485d90c0225b2184c8e30e0a239a057c527054e0d9463083b107520bd4184849914fe1a1430e80af0c7200a41d880e9128a240431f88b4815f005c00f816d015e16240334685854e318478e91e50c861a1438288b512a23e74642851d190d1a164a288b112823e742d98c868c3b0ea41f9861c8c7f24c470188c88c731c144588f9d18ad1876630836f0736417a300cf2123d9159e0f5886a8a4f221c63083f78dfe220a1a6c1d310bd09768ee8177109d0966199829b05e60d9205cc0b91116481c63041ef87660ec41998a14817331840158017069a159c24481ef1e42096447d863f1b961c9c2b080b9124d09666308567091207bc31c86ed069a00ac00b8dcb0e4e158449280b99c7615f40e380b883df24e437689308173318405c895512ca23ec46b895d050e066c2f28e2510021e2412e40b98d860ecc2fa86ed0cd223dc4a888d312b20a1c0cd850f03a202e4871893d07ee18743c387f904b21a2429340b991ee0a1c44c8a7b03de31343c386c701721e4a2b3c5670dda1bbc4a2456792ca1be44a5434d83d6318448d86ed122507ae63081eb0d8625c20f5c34918c2245c1a681eb124e160c48f41eb869a31844aa8965091224e431e8927123e38ec2b0857d11ae3c844ae828d03a223ec287819b03d61dd4300877289130dc4923434d98c249941a68893124212243498c610e0e0dcc1b78971126225444ad8d7d0c72249449e89591c760fdc2b3850f11a63c8447b819b050a1e1c3c6861d0fba1a14293469398c21c1c321913112e224c444c895b247d0d364908c61069a1a4c4b88c610e0e410c492891f0afa446a349d26518c10d36630834d24c912261b88645091222e4207434d92423184383837306e225c447688c912b60c8c49e80a1124625444b0864311a644c46f0828d039e2264480815905a21a4c1a6492398c21c1c4928e3b11a63c8414681cf11ee066c79a448986e212248b84921a1de3182449cc610692245c0768c610e0e00ac00b926708223c8444989210b0616244a881c7126223dc469819b08e23112490d22318c1224e07692670822224c48fcc371609224e63087091246247c4948dc512b6224c2198920a4cf0ec41d48371248e126a932d26512ca1c444a552658e0e1c244a252638c9649861b8840ea4af245c63051ed8056005c8f681c892b70dc41b7895aa4ab194429e46018ffe180471251718c8a103a45ec3730a6e14f42c29170917331841d883a906e222f424d87031172491e3228412a47f10cc49e4a7f8762191453f5239876648ce19a9256a44f16cc47245b992a216e44b2426f8c96104a0f9c17300cd07b60f9826f03d9488e3838924a43b24c43e7c64b0f9d486e1d983a90b0a174a877c703110d373613b8dcc92b712cc212494f92b615bc4a748d587660dcc1b790ee8adb23542b689628acf158c2b388d299db19bc7394285850a33b2903c6eb110d47de321853aa3db25840e0456d8ada234a8f2c3b3075237ac32f86430ba5477e1d983b1054e4a941b34917922e25944b187031225417e49189270e0a24924b8d05f0df61c1c4b8505f92ce1bc44b2496b8df6223a48bc96b12361bfc48b496b8e1a1c1c4b54441910e1bfc445443586e20dbc4438441086a212c82f8874a3bb00ac00b801f0052))) (q (q (ReplayFast.packedGroup 6 0x23a2146c3270642241212ec25d04e3074443c425d815e0dcc1b88c610d360974057837306e209c433a862a84e309c411e828998a2216c166886684e331840578f03047d0976057864104ba221c43c8c6101a21c3c435425d815e073c3538124840702bc3268862839f02bc0e782030c9619042dc420384ba03440e78185015e213c1b983710d36080a12ec87903a2318211ec0d110d507c631885650cb10746068886b0e22220a0e7c0af0056005c00f802921c2438c9318875085e21c2068c0af1c2607c405780d110e2192c0e8884f002e00ac00f802910c6498424390e1039e08f4199886705aa314211ec1f1015e0344438864b18c20d941538ced110e1bd444741f1847a02bc06888710c960ea400b81d1010600ac00f8029060e0d7c185885b03e2438493086b512da47b421a423d815e0344438864b03a2213c1d4801701060dcc1b8823d0c561a846e341cf815e005c015801f0052073a11ec37306e20da4101c62b076200a433a869901d22f1a0f8c3710f9d07be1b8921c83a302bc068837110e2192c2478414804b0dcc1b780250ab1034605783730056005c1b8801f0052034463081d10cde07bc87088830e1618ac320888683df02bc0e88dd510ea19bc1b983710c561904218888683a3034463080af111e220c37988ff110d0346057802b002e007c01487250e4617a205cc0b901a1073e3928723051906661118c508173127c250842d10e902be17d825d21da02e4057888b1106066465f40b984ba073c05c85a903a207b60dd8202817302e42b3920309e63adc1b78371084a07b468e92991a6107b612e80b90ace480c279836f06e210941d983a903da194432985d31a4634ec20691e083db02e42b383711d6e103c2068870839f02e42b38eb7240613cc0f683a907e2097405783b307620dcc00b8371010a17640e7872b0c8e416431582a103e21a0415d81ee839f02e42b39203015e1c6c0e741ef99ca2fdc69d8d35007211bc7b940b987520ecc12e81ef06061764179802907620c140748fbd0172222c11e884f19ca2fdc0778cb681730d7c05c41ef84ba0a6c0f7827103da0d4a138c79d051107be12e829b015e0dcc1b7836304fa09ec0f7923900be1944323855f0b1a09c21a9c0af04ba32fc00b801f00ce02fc02f432382f2367212ec25d05f702bc0e7c857039e222a17ac60317f10a5610d80391ec109c605783a9002e007c0338b0507e2463a12ec0af04ba09c43218017003e01ac03385831b8509c61d4825d04e20fc42c18b0484e3463c2c1886e84bb02bc0158017038e0ecc1d485d304ba0744686425d815e076e42b8863033621ea0e8c4b7111503462528852804b0ecc00b8025003e00a41b787ed03b617d2057c0af1c3a0342057c0af11160d4c0e884b6847b220c2db885a84070dcc92a40af81a2222c057825d07660ea410185d303a20c8a101c0d103aa294c13883a9002e0bec06881d504e2080c102829504ba0ea400b801f047a020c08983530b1238ac13e8942852b09c411d83a9002e021481c885a84bb03440ea8271054608142b09007111602bc37483b30752005c00f825d0ba6176490d8587110e01a47198863052a0b2417a86350cd6219a14ac335002e007c0348537047109760ea82a3040a401c19a83a9002e007c14a80831f7a14dc076836300d209742c48434852b08f414a427184e20d540ff8cbe86ab03440ea824f11aa0942191c1d506450a5e14b835512c512de43d85b311050d5614b89590aca2542138c3a907e203440ea8271076612a4128435381a2075444580af0647390c3954297929e158c2b4895284e30dcc1b7863681a30ecc06885f903ae222c447885f110621fc05786ed12d221044018825214221ec0e8872b0e52221c31785690cb23dc414b8863109606d4328817913ce07bc70041d18b0a09c2068c0d10672159c36b83230e36222c0e8886a864703441b983710672159c368862b0daa222c30b885e81a3222c05780d10e3e1c741aa41d786e60dbc8ad40d1911602bc1d9802b002e007c014886b10be220c1a984b703a2034438d85f710fe480c87085e71a5e136469e41d190be220c19180af0dd20ecc1b9836f110e18bc14886150bee075c2ae85610b0215ec32c881703a11856148862f015e1ba4373886705a22c841a7887b0f5235e4412887f0ad2196225bc86b015e0dcc1b886d30d9e18ac30b871b096e12cc443885310ea0554427924b086221c21a9c88b015e0d4c30a886e8c2f220c05783b1075200ac00b801f00521cc487080d10c8a21fc24988710bce11ac69b435390be21ac4418323015e007c1d983b1075200ac00b80290c2e07b41a9873121c203442fb887f0dce179c4338d2f1a7a0b442658c510d2634da1a9c0af0dd20dbc38d88870c5e0a441a987a9104a364432c461786de336c67086172406256c94c461799c233741b78ad919b5185630b801f00520dbc1cc839b0c2a080403284b7096602d231bc5810ab9185e27992028c2b0dbc90187310b120e62309c27904fe08222dcc92d0b7210fc21e89488b73225c365889a885b0dc41b780b1085914de1d4801701063ef48d743558056005c00f802905190bee042829592da216a146c43521c109c61d983a906e61c9c32181b30bb214da0f8c1f111d6489c47341f18b7216dc2da895483db13fc90141d18ac2) (ReplayFast.packedGroup 6 0x365c8258407086217ac096851518b104b6630834b0e25041661885b3189a041427386a9007649bc3e986190f62146c1bb8f0f080e3284087862e820b00ec618804b08ca2e9c01e92b50696139c60d926f03de04a4097812d0fa61f443ec86190f62363c3dd876f06ee365c825840903a610cc2188d7102ca20044038769012a1e5c082873304ae065414c462f983604a4616461b9f4a1e3a30cc03b229a415a1a5cc610696314230bc6f1146918567598c308bdf20542f745f18d6a08dc95a802f16a517a627584d91a2d17961e286b50232466a2f0c04d050114fe20687be81770f24224877124b5016e02380350a7e421c02d80bb06f10206025911f0c061f447e88d8f01023dfa2dcd29f20ad16de25b85888b67315c1e491b9187916266d583ba81e703fc0798b8a8b0f1a3457641a9896e118a00bc0170351013600b804c8b0b005c8724061802e01822c0c0171b71122e00b848a8157005c055457b802e3baa059c017016515b600b8fea8857005c215456b802e3d222b4c0172551159e00b92a68ac7005c94d455b802e29422acc0171eb1151600b85f08a6f005c84944b7802e19c2252c0171f8d128600b8da6891f005c6bf43bb802e0eea237c0171add00b600b802c88971b6c34044358da6140a217c2271ecd10b63d68cfa882b1ad4207c3c9081e086c71b88731526101c2638f26881f4a043e9926f098e43d21f8c23321050f4e04c909c8017090c00543a980720f247c983a910b90ece20683748763087476b43a98c12131c0aa8c60842f454c6d687af0ad64a82090cbc7024104e67b78fa5223d02862cc83c907c21f4c3e8877d1dba40146c787bb042e112c7bf904b014204e21c0c7510f050dce2ce844086e31a2c2708e8d208d0dbe20688c683e304cc0f8435590123a9a1a9c67f05890d3e20684db1fdd0d36201909c865f166c22682b30ece0f4a193c04708a2397c2778eed024e10640458e311fd10c962ce875c85fb087417e42dd86721c647e640819f7e074c858808105260b72190c4511f650c0e0808eb485fb09245508ed685df188c23142eb8d2e3c42123c045079e1f443ea8d8f0e8a02340458b5f1d9e09161238245013e3af216ac52b04710b0e331873082b3198c39441558d520f0c87a821b1c6a2a4c1da8f8c82a7054c0ae815902aa290215ac3ff080236bc2ad42a18c9e3a7214bcf6b05fa4802148cf971da10a3e17782eb13950a364f5899905aa277a129c71504a50a2600b8ea9164e1b8a142ca290ae628c2138c4491d89099e69c81e91a1509761718082847b0d7c398420384563142100c1310bc107c62658c1a83df0f249378f99070107b601a808083b71f443f541d783aa17da0e8c2791d0d073e01c8bb281a3318c4398bb6815f308462880f918ad020e31d82850e7a1a3a015cc9b18c500a60868088804b38742fc401f8402164a00bc01718c20344057886b1106007c38688870c8233b200fc01718c20344435896b1105005e00b80af06e60dc437487210e2e08f400f8541004a0a44014864d0106220c447910f064e00ac1a78f030c56199c33a86c910ce2104166882510b607c40e740838a820dcc2b0856d052e06d429d402b8f4a39643d48825047a0c9c0128291003e02bc00b86e90cb2186431986c90bca07ba014c017015e1c5c4478025003e1ba40148863005621044128aeb1ee100ae11e8327004a0a4400f8541002e02bc38b86e91106443c43385690d923dc457d861b10420b7c3ff885b0a8a3c4c1a64029847a0c9c012801f0a82005c05787210dd2218c148837305961e8c57d87a90ac20a5c3c586490a76064c4814025802e02bc3908886803f005c0578721110e220c012801f10fe00a4015823d002e02bc38b86e906e60dc4447886310ae0c9c7b88fb510520b7c725877910b619d4789862b10be19240ed82b4805700a411e8017015e1c5c37483b306e60dc40eb857b0bf21a6c015886310f6216c16f91aa805708f40578f131c963142014c017015e1c5c11e864d06e60dc43158675051a199c374836f0052208472c888f065e1b24634885e805302bc326837306e218ac34c823d05221ba432c86331b8e21c200fc017015e1c5c00f4025802e02bc38b8561003f009443f40178056005c00f802921c2074463080af01061a643528e72814f19bc3208f088107029c0158029002e007c87083a9010a020c057920303da218c7ea826700ce32fa0f6c0af002e0ea40428083062610d432080d110d602bc1b9837118a218ac165867510cd073e0f6887a817304fc61140a781a221ac0e780af05120c4c62880af039e0a241388c6104ba054405c8f03015e0c4c43388830cea0b0c5eb80a710a6190443d83251aea221a05cc27118c202bc16582031e0602bc0e7828906261afc337888304e202bc0e78289062609040c982cb04ba05440158017003e00a4870888f0172218c1958fd504ce07b442088451096215c43d87771be60a3c2b88bfa851309c463080af06e60dc434d8f03054219345eb828885f70acc65742a186e209c463080af06e61a6c6288f0304ba05440e7802b002e236c15086410dc22f5c0e4830311bd0a861b880d118c202bc1b9869b18a2236c781802b002e1cbc676864903920a8418188e711ca0bec1928d7486070b7c81c88f70b6a23d217dc8df058622fa150c8f905be)) (q (ReplayFast.packedGroup 6 0x3409c81ff007e14c40258ad31ece03b410d8f1f038a061c2188d8f0f761ccc6cb8f7f093a090c09380cf0a823eec0729133197110c603b8ad30f5e1f446b9926f08da315a1b9c223247904e609c8c5d041f01dc20a81991ecd04e662e8c5b18be315c09c8c610c22083a09cc00d00ee2b4c0808c5104660dcc839813918b1083e03b8ad300720f243f590271556231c3e88469041e1cd21d9c3c322710e061a58c9c86ab08cc92f432f98c205961e18164865b132c23943278026414a14cc3ff084906860d08c1e8273128c28d861c820b087c01b8f3681771bcc508409381263fda045c21f2061003603b8c3d001a3d9c1148c5100720f2446584150115025601c91d0801b00344b68f66811700344e24085806e136c8744077801a2ed202dc32d1861011e22b8ee6801b003402d8047021e025479e807300ee02146188615020902161be805b008e02540878457169631840458c59021e4584042408b80b6011c22b83c500e6135c1dd859524de012c1e487d30fa2363c3dd808b094e412a006c05b008e043c04a8f3d00e601dc05d8c310c2a003205dc05b008e043c04a845716960f142b583c90176316402d810f08ae2d2c63084d724dd02ee02587d11b1e1eec045808d093a049c121854101ce37bc2fd40a1a4da3d1a04ac05b078a011c0878f3918ba30f480b8094810b4314278813f1fc602b457840818a0e281202dcc57010201dc1e48085014230c402d8fa10fa2363c3dd925b217e31741e3813918b1028604280bb064e020603b80810142016a0f7c7d30f620eca040c081010a428c1c0412f874a10c205dc12f017602046e8853e825f020404281071e7a02ec8e98b88817701dc05d812f053102ee05d812f8c1a46145bf40bb8102021405d83c9009607bc121819316fe0d5409785990f82183c19783ad18c239dc62c41ef811a3f446c786030c1e1f446308c5f224607ba1cdc09b01d50e0605d8355879231441aa85990c1e0cbc63081ef9c7e316209cc56b18bd020603b80811862016c09c81ef0a9634220f7c3c91f421f4c3d8804b1f82454c0258b73008e312c1e381a1989a312c2b58c46827301dc040805b1862183409c91ad188904e627183c90d7230f2050d1150fa61ec430683c90701020604080a1017704e462f40a18102177c05d80a11879025604a84a30f0502862ef804702a2033411081a10312025426580a0810307bc0238081064f3bfc62e41efa3a6315a040c5af173d011e61081ef010a30c4738839b0b520f2402580471f82445430690250faa3c9409381330e8a10642dc8f450bd6434c62f8c59022a0f140398326808f02146188e7107362dfc023808118bd011e61885df010a39c45bf8115073616a41e280730792011c04a8c5921a60c9e57483270b02378a30cc5232301185661e803b22c6148c62f91810ac631621cdc1ef0735113e01a8742873730c41cd8c51253a31721cdc08506fa30c416481151ce20f141ee82b30736113c62c8de316e227922f5cebb188d16e675d8b868b6734d46e88d0888cf02648d944098c1a181c6a143a782260222042c08518ad0e0628e846706e902160428c31103e3082042c08518ad07c68df88c6817734242048d36810b3084042844d01760f2485180af074e31420edcf810f5d02ee6108f9f03e2025661e8c5f07023162042cc5723a62dfc610803d012a021462b409598ae025462c4085889a31741e3929d010a3144057821b01760dc462f837318c1011e01a8047094641147e483791b1e16ac0ed45afa3a62dfa2d2c75109462e822a5d1530946012c7e091531a621d4469b4467907e119a29fc3c900ee016c618853f1f4236945c4453f973e46143068d3488cf16642338edc876714741d94095a2461f443dd83c9012914ce12b85b70d76152c7bb443189b610342d744098f060e042518d30865f4474891432d898e3b02097c035008e0f2419640bb81f20cba02dcc3101760034097805b1ffa1f443dd849d0a820f746c78d970486496c27184110812142c9418a12881317ec3698bf285330034618812f00b6461a05dc00d025e2ef402dcc5718620a6462d805b1ffa1f446c78f7f024e1f4c3f085990176138c0258795081214fc628440983fe20d41188c21021a31647f188110576026c2998f1e80b7138c2ef819322b21f4c3e887d50f621eec3a2805b16fd0c9601a90b285330a646e88c9285333cb462e425788b616941dd412f825e30c412b84e318be4a7c84b425782723222097c00d025e0f246188bf104ae3e82097c12f1862374464b929f22b104be6188dd10b72359a04ac761119501261199072801b30c4097829920ae1f4c3d891a720ae1f442ef832520ae1f4c3d8803b06ee102430c87d10f76363c1e4804b0f1e365c024849d03a635c4400809503120032192c32517d10a660978c312282095e3e88d8f1ede2f0a097c5b3025e30c412b804b16e6316212bc3c51862095c1c084e71d66306c5be81291e7e043c60f4257878a01cc2b18257021e3cfc7598b8884af139c60d8129185505962ce87f6825f059409742038436410410141ef8c3645020b2cc3102720592040d017006a02020b2d1b1189904be0828c5c825b030c05e839b12f104162d98615020a30f401d8c3100962dcc5bf803d256a139c8a081ef0fa61f5c3e887b10f96363c3dd91d506ee) (ReplayFast.packedGroup 6 0x158c25384ad166632d469c84db18a112b625386bf069e2ccc12a80730ac600f495a859d078e419422383cf18a212b46598d0b025203c48a987af1b1e1d7c80544ada0a21f4c3e887b122a63294078882c894f002c35f834f04aa01cc2b184a71fbe338a253ccd11e3633821a7c6bf1fbe0d3c1bbcc49007644ec642434f869e0ddc1e784a709ce1b2468444a7903e445c8da8ca486ef0d3c35f859d04aa0f1c0399065088e00a42b58c5106ee34c430c8d0886ef445c07f8f7c869f0f3c35f8fdf00160d3c62491b919ed0d3e35f859d04aa0f1c0399065088e002c1bb8c1d19be334401d89c9069d0dde12a83c7001615ac66f8cd10d9633821b9c4ad04861b0c7c442558d7e0ddc5998fdf001616741e784a704aa0dcc2f4817f079e344491e45e999ae433443984e51a010dce2b183cf0eb2184434985e925220dcc65346118786167435a86a68bd300e41e786931bf6184466c4255894e1afc1bb8b3300161674367825502fe3f7c5998ccb079e2f447f690511a7109561e1859d0eda0f3c34986db025203bc7f682550bd2411a36dc3cf194e32ac07d81311fda4142367c4a70d7e0ddc5998fdf0016307467183c30b3a1db43498cd519a603d48368fe48d2700e41e785230d263a643548aac894f0ddc00584a70ac60c345ea44a78d7e0ddc5998fdf001605245ea86cf1892304c665803b09b2268c28484a723011b3e0058bd517be00ec291918117e51b2e01d86ca86ef1afc7ef86cf0db634cc1bb8c448db7138c74b8ed517651b4601c8a4c8c3300ec30c46cf8016337c76a913d17a502161e780848d973f6477946c9807640d47794029807a00a235fc40f18a5136e078882d0ed50dde273888c8017002c1e3803d1e7e03b41d38e711dfe01cc2ce86bf1fbe419422386c918aa0ddc624825b188a136c20683cf1d1d0dde01d8c51237e31841bb87b51b662cac62b46c98b3a41947ef80510d92116427b91830da6077c6cf913502ce35dc26146c98b3a419420485d30d2e06460c8846307fe3fc235fc40f18de002c738840f18823b54638463798c2349c6da8d2888e735546ae8db51ab105fe1e1876c8017315431b800b1fbe0144239817f078616743b646a780720f3c12d869b228a45420bfc6a70d6a045c8b08b3302ca13f41af90210e5a1cc429d8dc30daa408c0a7817e88e718dc0058473079e2ccc7ef86a70d7e312410f90310e961f4c8fc86c90ac613c45a382bf0472237447084e518311b268068d688d7f00e43498c3c8d4f2fd41e7825b07c61f4c3d8915317651a4e3498f368ce3190c331400b801619c4353863681ef32d469c80f720da3f9a353cfdf227a34cc01c8d09079e148c77991510f66096c3ea85fb207634c2350cff105011a3e21f8a12801719c431b868f1fbe00e41e7913d106e40c43a6874b0f661f4c3508d47198e47e48068d5f1aca002c8c146a180723bcc684468f8c6e19c41e78fdf0d1e44f441b90310e961f4c34d900d1ac91a6e01c825b242d1a4e1e780390a4608a493a91508d1f38fc89e8837079e21cc2688d308ce319645d94667a2762fc232cced517e1191e1bc851b225d18de2078d1b0c6e103c5f6840f1a0a022c01c874d0e961ecc3e983790a360f3c0b2900d18c118de31b840f0c8e103c89e8d1c8c8f300476a8be08c2318447c8463d84f2109a31bc40f18dd18d60918c23109918ce6a9887688eb00dc10f9102852b07a4319404795be011a0efc4f703bd09560b28e990a360a520efc59d1cee1b4c89a81df04aa093a001c44d081a136c1a7800308e90cb63e987e1065918ce10e91888c5f02ac140461b9d7e026401640478786042c023461586be14022fdc6ab221917ae119916e8b73174425b8df489530d541e1810b08ae12a42e945b58032008c778891d038d16be08d884c80071f7c0018fc48b4b1b34394454b84ae386c6d4453f846e439a254c6af0d3a490c7a3437b8786174c1bd8492894f146c0b244a38786167435a82330bb111ce11c8e9888db1db411c40c98c260322234c1431cf510c62be8a58885f095c2c4441b899a303220ac82f1f11103e0068c54881345b4204419188c60644201802c881318a423186230a750f2633787170d750ea638b8fcc86fb04944c290a513110bbe25485f6841f12dc17786ba838b28b42ba8a2e830f2b048b680770dc5033e53a8a730ade29da04ac9b1135e15bc4d9407784f637c4488405b881234fa006c18700ee2b4c076800d00620f2404a87d31d66016c937409598ba003403b87b10c3a146c3a59031043602541e18fbb240a131c819926e801b033c0e2837d041e00345d38603174900363f5929f00190df603b81c5019e177c1078f67001a2e942da85a50c39003603b8f67007200340c983c90fd6231c8af87d10c7a363c3dd8d97093a074c1138f16841f01dc0e280cf079247cc5d241c5812a01dc20786a9019e07141078c6106fa18245d3437d8b5201dc01c800d03260f243f588c722be1f4431e8d8f0f76365c24e81d31ede3c5a107c0cf1c5e2e9a0e2c09500ee0f0c067800d038a3d9c10d8e49174507161ee80cf012a01dc20786a906fa15841ce8c6110da18442b18f2508362e820ccc8230985033e0678187885e01da067c0cf18b904e60808c50819f02540678077082a06641d4409598ae025403b40cf98ba083c62e80770072))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0e042298da613dc39740cf819e08a42ba8a9a84532a7c2b88a9c843f17d41c184c4841f28f4534843f14dd07760ee8ad70c5a2bfc1698b0883d33d0460b8c11161e2dea0f3c1e903ce3d0460741e989ae132c7a08c1083cf138464841dd86922a9c56b41d5812e04940e6c3a1131d04168b4808d9e9e0e2a00cca810859002e0058c54801f1d54046400b881e0414682800b020a103c5c0800f0032041420781d5006601cc2b18d1f195a04cc8228e45039907560078019078e167403984570775041600c8073001e158c1e38daf08a60754082855b02c9075661e800b16fe00640078cc918b60a5462841cd9f460de426b851b065d066e35885da805719fc160400f987a002c207819b1702066c00c800f046e00ac0ea8b49081e34740e68c7504b6388417487d28337003c0158019046e066c0eac3c70b3a01cc1dd84590a95066e00c83c70b3a01cc01583bb04ae003c11b800b1f9e1ac42c485550bea12e41d083888057002c207819b00562e020cdc40f0056066c63841cda53a30c20cdc02b0032003c11b83c7081e36a428d8b0f1a3d00ae00c802b001d04162ce854f07d500ae03983c71b5e2d2411b859d1b523f3c1f586b10a9e155429d400f801e00ac207800b170100ae007840f1a3a006401583c70b3a01cc1dd8459088e095c2b5800f081e066c70d90c90a661a8c62881051959066e00c840f0016003c1e3802b0ad601cc12b8c51058a066a015c00f081e00ac68e419f865a448a015c40f0056347a044c04516e500ae044802a833732b415982071a4207a44d4400f8016003c76a8b9e832320bc10a82c0831f050c36e84c281fb1c241688c6c801f03f4007801900e60f1c6d78447001616741a9819103aa081c1d0818f1bbe2b2c5648abb04b601ec60c84e10de62b0c2b48acc8323167403983c71b5e116412b91830da617d43f68555049e18ac19a86a30e56190c864418f9a8a07a465a8c51020b318407c8370801f03f400c8073078e36bc2ce81d5020a167407e801900e60f1c6d7800b040e102486484b716e2083c23186e90d460ffc1368ff105de003c0c88053070a356c0cf8c5b158a2afc55c8abb0a421e9a007c00f0329041607e801900e60f1c6d7800b0b3a047c0e6800f031e081c20490c9041e1a8c136819b020a44a47d741cd80e60f1c6d7859d039a0756729854f031e077417741cd80e60f1c6d7859d040e102486484b70322015417783851356067e6a281e9196a0224133419b9312265c0cd8984831f153c89a838f0cf240ba082c1e918b503f600c859d00e60f1c6d7845f08c21174066800b01fa146c70d818f0c92176410d8104831f006403983c71b5e03f478c8511078e01cc6d7845d0b3a117c177817f84fe109c7f840fd8032167403983c71b5e1174066800b21923eec10d80fd1e321a8c22281050a46316a082c19f03d2067c6a2802b1a7103f62aa8519031e0bba03dc25b1a6500de1a28fcc803300dc00c8c42806f00642078c6f00322fbc2ce803702fe006410f80fc806f00dc2ce854f122244d4082807b04723a6429b41379e3236ba06bc0d71371041600c8c63045203f65328c7881af26ec16589bc810b15542fa403780322fbc00580371d92006463e4037803204145d64019881e00dc62080371766021406b80190b3a0f0c23640198a9e44d42ce8911069e00641c783c31d3236a47e7869d026e3f3206bc03700162df404280371666167462483c30eda314465280f501ae1e7c7a040378016103c0e68b9b039a03f404283c30b3a00dc2a7913512220d3c3b6807a806f02140e6800b006d01ee10f823910b100de599859d006e09545d0403787861db41e58037043e21cc03d84c70e92055434d8b9120ce2eaa0e6c1cd081e09cc5dc41cd810a167420585611ca6153c89a8911069e00643c8838f103a090c019840f0b3a177c177887d10a221940e681d50a92215440381e721363832205c27300661d0c5e0427384e602121a7c59d07860eec29b902902c909ce01983c30b3a1db410f8aa90e9a1ecc32342558ac60e8443641e58c5610740cac3a107150216005808516fa02146228085176600c489d40d7808a00c439c90031c9d02160058085173e196404280d71d9234cc7298243032902160428658832b20cc2c88c8c826f107470d413594421bfc51140fd80162dda06bc40f1a3a103c0428bb8811304cc2658fa2805700cc02284cb22463e8c3e987d5026a04dc3d8874521120de45af840b03ce07940ca82728017095468382550d7e3f7c69586bf04aa002c599834f011232bc01e92b500e6158c631802b1a5102261a786bf001609540448b3317de03bc6574089869e002c044830d0ac502261a786bf00162ccc12a808919522f8c5928d1481131afc0058b33069e09547ef80890a463d045dd40899816330c5928d588057035c8f887628017002c12a8c78801703f401e834f04aa002c253802b095a0c04654402b81da022401544ad80761afc2ce80fd00e60f1c83284471f0a0d3a253c2551a0e0d3c12a80fd0052318c07f83c70d7e16740399065088e3e1a07ec2550d7e3f7c07e8d13180e04146aa40fd869e095435f8fdf01fa3d7c60540fd869e095407e84a71d122f8a07ec25501f9129e2918f4104aa2eea07ec0fd17750d3e12a800b1869095635f825500e600f47ef834f256a) (q (ReplayFast.packedGroup 6 0x2892041c0750c6901ee012808300f602e4745816d02f20a941978ea0817301ec005881b0172048c03a81b11faa070c2e88daf1e32190407241b180f6009404180b902ce048c03a800b0b3a174c2ea83ab074206c414f81b91bb6156a0e6c1910cf60af43f68280817301ec0128dc5012a0de44c68999220e266a03dc0250106002c05c81cd01da048c0b482291c26416c17c807a845337342ce85d30baa0eac1148de905360cba114c32701d6064433d83330791073605c80251b9602541bc81cc81730094041859d0016206c05c8123045207540c18285038617442508500850b01d43268df50b723c6433a8f1f01d507562ce82c1027e3f340ea42298172048c012800b0b3a174c1d583a10362379459f8c95147620bc4f28c51141e0b444f941b18aae1674193905b0716152c7138dbf1f1102e6012808302f6061428080b90399020e1b48097024a26144cb8999131a15c41a58ce2804b002c012808300a206c415481f500ca0e2c05490ff1ab6020c012800b03620aa40328051071643fc05490b70b3a0a1435186971b8608a40c88e15084e0ffc6c282c124f2002c40d85911846263a142c59d0ba6175474f83af1c2a11ba0d8c083001600fc01280a3017e06c46ad805f238d06c6012800b014606c4091817502ce0a543518697073506c60058083004a028c060881b03621a8c70885911b86070c611821b0ae506c6028859d202a3a7c0d88de5002e1cac70a86d51fe236320d8c59d0ba60ebc14280c99846085428c8c508147025c0928411237e2642041c0250b3a020c15487ef03ad020e01280830b3a03241ac83611e9e028c38c840a8147002c041835902da3a2c2ce90150362005c051805e8363002c2ce85490361032600580250106167440d80c9024605d40b38075052a1a8c7ea8f19038617448324295a02a1cc43968de50daa1b34193927c8193002c01280831036167406486a3123a070c2e8829503020b042c890370c6a10ba14ac72101cb025462d40c9804a020c80a8e9f01ca03241d0801b1c2a0e2a072c731242617a43008ff0819305bc07281b08107025c09289970192020c4cc40258b3a002c01286a30d2e0a5401f805100ce01a40fd81f50822111417783830af60cb429b8e270e323e222bdc1fb1c22014401f881b0246037c7dd81c90c56009c20245378d46167419681851c4e1c5c7c444458b3a009434b800b052a00fc028806703f638440c886a300d2177404b8125088a1c642bd8362888b1ba40c98997133226344cd8989131615bc55140d7888a035a299c7ed04110a5620883a1237e280a0eac7ed0c2106c661181cc810726142b88c5a804b167400590150ba617541d7821b036200fc028806700d207ec0fa846f034606bc04182ef03aa00940c1817d06b20a540268122804b167400581fb03ea0bbc0ea81df098e00940bd812301ba0dc429940258e3e00920eac2c114c5020e00581af034600fc0fa81fb0b3a025c09281d50a6e177430f8191010632ec38e857b866a17e2041c6e90016064c2d480828a6f1cc439486d5197507562ce8f3b0a0615ec369821e83630e8429b81230362075480a859d0aae186431683590e3a0f22316d01503aa06c409185570c3237940c1883d0c251866398872902d220bc8cc8d5a8a6f06c40ea818502fa0d641b083a1020b155c08241b1801617541d085570a6e068c0d781b1041225bc861872b105e184e1b88c508a6f16740ea83a10aae13dc2ea821b202a184c0bb85370c32379438d8371220a17e230cc3a1167e11b2309c3a1039a308c1bc90a7167e356c38d817b0c2317e4160824e8bd31cb439886d51d0911de00991ca81bf01d42ce85d101be11ba03dc00b00ea206c03d864d0b723c7c904407b80161674341881b03860c9c10d85d1241203ac2b58641088e0fac0ca8383167e354c03d8c508737206c2ce8f190c5606441cd43799c0e2f0203ec63717dd01ee1bc8bc100fa1d3c3a58db30fa611dc03d83e88b23167435186971e32064492240df81be41922b9c411237e11b454b8a990ae629c2270c4e109ae303c34d8d5e8b1346cc1c58e7b1c29156e769854b81d620bc0c885f9057a093a142c03f0b3a429c20a832723660b0414280e6882b03940748ed31c4e10522a4d0a701ca0a541934537898e14ca10ac82f042a0afa299cc6318ce03461e580d08a472d842918b670e1a2c7a291c7070e0a1bfc58e452196062c0421e8a488a332a445448a8d05a22a2a26dc9ed146e0b444fe44bb936a26dc4d944ad9aa610fa22dc45b2399129e77e850088e7283c50686eb14210e261c48c6288db34cc5328bf4888b1114169904c888b275c16f89e2887f10fc3f18b0c887f10fc17182d7160d10fe57c82d115f910b64fd89fd0de6280220dc2c124120a1615e8190802f174c2ea83af002d025604a82850aea15c4515414fa2d2053c25d87ec88171fb41e4c24f0bf10e266338c6d09ae28121bcc47318150dc64ec89ef05a20b8c4eb434f8e621b3478840f79a6603dc5fa432d82fa05ec39283c906590d261c2898e868b442c2fc434185020e842ab41d78c26075c104432f86b2203419c8f88865b20342fc40839312262c4ce898d152219ac04142e985821b7410f42c1868a0d042fc4295a38a0d846ad81d79b0a075a13fcc0708363022139cf1901c909b687e88b284cf) (ReplayFast.packedGroup 6 0xaac15483a108223602064c72b01b902e60058025046617542ce881b01c2032406d9233026a05641ae86cd213a0e8405c4197899e13648dd4105933626144cc857518b502e67a78557020a0a0406180b882b3149c283836b1762374c152862703d640fa09ac0db078e032400580250466175429a851b026a140c1ae82330baa14d40ac41358a0e3c7405581e3009a020c61d40db878e03240058025046603842ea85350b3a0eac164831f062e047415b80db057642742058def026a140c161413584ee0bbc28182830dd210442028383140a26845058a0f13e6280c4df815d08d60c3a064c00b004a08cc07083c70baa14d428d859d059203241ab835b06be197c09a8def063a03b40bb81e300c2079c7a0827e826b1fb4140813502e20c8c2534135874204d2055c0ab00c104d67a7838b0822354c6ec852115862cf45718b39166e2cec376819681930e84012800b04660c7c08483170baa14d416485a90192360c0a8872b0cc60a0c5078a1113e6276c31d8cea8193155c012800b04660c5c2ce8def019217e206eca3b03c503261199105062d02ce4fc8a210df6289a055c0a3146a1bbc51940a38e161be451c40839442288c2ba89ac80c304d4512402580163744012404d80323202012c025001614d4041803f014e01442ce80611bfa48cc0ea91d906ca01340b98179007e14d405380a300ea308c14d40a39b1a0a74336404d8016014401f8067034e46cc0268123184618d420880b313250186012808300c2028a053cdc300a214e4033406180a2002c01f8535103616748ec8269015602fc030812302ce05d403a80df0756173c11480650b12123a030c0ab017e002c01f80510192069c03281e90716018420080a701390326055800b0a6a01448ec826910361674064866d01c2363420d821514f1032629a881b0b3a173c2e680df019102ae005805123b200fc29a881b0b3a019c0fa81a70156048c03a80df009a3c6424785cb05022b7c06e844a815700fc0bd81e9058202ac8d940a7834e14d440d859d1e32029a14ec1ab0b9e17342d2828e853710447ee428f80a200fc016834d1b5d08a603a80e10ab507a62088075184646fc45541dd80a200fc036838b034e02cc8d941d5807e0d8c737917e837312b462841258e6210d4395409797ba0b6a041c00b004a14d440d859d012e06e40419233024a048c6fe81cd02d203840ea92088173108405a4083812e167400580250a6a206c04181231e32161462881dd1bca02e406e8adf0d021b3426d8c6103d21bfc38689fe83d327ec4f582d1146502e601281dd001606fc40d859d0a6a025c0918f19024a020c05c813f0ab502e6005802503ba020c29a826904ea09dc6f28c511036167404b81231e32161409281d50171078e0f48c80817303ac0b586191aa602e20eecc51004a020c005881b0b3a14d404b81231e3216140dc81dd01ba106c0eac82f081506e604b800b004a14d440d85cf01be048a0d8c86510c20b5c444413793f6185c51940978b3a002c0128535026e020c04b8dfd039a06c42e580110b0a12dc0e0909d003a0ffc0ca41b1801604dc0128535012e37f4628812182420a3c4f082f1137104864c4898705da2672070c0132345025e041800b026e16740128535103606e4134922d04ea025c2e585b701be39d40908e0902f5025e01281b9245a002c0df8083026e46340ea8c510362025c0bd8c2301c210520eac13703aa31420dcc083001604dc01285351036078c0dc85cb0b0a037c1a941b9837231420f1c13714f107560ea81e305ca0b644f141e393760b3c4de41d5931607544c34121978e0484628898b03ab0b344c641cd8fde0a8c0eb41b985c206e44c682df131104de2ce800b004a14d440d81ab037a173c06f8c23010636bc09b8ed3005a0d2417741378b3a100c3c2809d213a3fc413e86790791037e03a8136814f07ec01f804d2366073416080e680f728ec630402580f60144005803f004a16740538de503aa384413485d50c3e06bc06f819100ce0254092817502e632542918c5109b61c2c3808a3283ab00fc0fd829f00cd037e6f2821b035e02541bc8572814f01ec005803f004a167405385d70baa3eec0e483af004e037c092812303aa156a06fc00b0386175470c8fbb0b3a3d1c6118215130e26644cb89891336262c630870b0ade0b4c6a38bfd0da2318a053c00b00f600fc02880250b3a08a40fd81a303c6029c09180df009a31440e6837083c70da419791c4814f16740f18c23042a26644c6829b0e1a1c1c93b899b014e26720f1c00b034607ec0f1803f0b3a01348d981cd05823f8c8ae809706fa26344c582cb18a10a6e6368fab215508a610d800b00f600fc028802500ce37140b6c09508d901ee03d859d0fde075c13b816d004a08a4092812303aa0a6c20b4285885a0a1438686fb14710a6e1278f89075219bc25884b324fa0e84915422980f61fbc0b68e7504510a567518c62850b28c437b8a34845301ec2ce87ef03ae0a740128dc91b9e08a46118999131a266c4c4898b0e1a407a114c07b0b3a002c3f781d7053a05b411483ab0ba211dc7a3422980f616743f781d704ee009404184a105120f220dcc9bd2422272a0d8c98d133a0b9c4c3416d8b3a01ec3f781d7053a09dc0128dcf18a20dc441783c881cb28cc518870313f502e64f489f905a2))) (q (q (ReplayFast.packedGroup 6 0x16741d783ab0b96023403181351e76142c36987ed0316198c092923319de0774713821e8317023400d8063001600941d783ab0b9600fc09a850b0a6a0d740538124826b14d4028803f0466206c2ce8135246602fc0b8806900ce087c24791b30db20f4a09ac051007e04d40da848f062e0c7c0ba816b00d2087c17484671bc104d6028803f00d6019c174816f1b1a087c2598ff0818307ec12f835b01820aba031c01b011a172c0058535004a1674031818b0cc604d49198d5706d507962118099165d04d600585cb078e0eac29a8233103607940da813483cb014401f8067018a078e211906a8317002c012801b011a018c01f80510b960f1c29a8233103607ec12f8e9b026b0c7c18b841122ce0474815907b1bc1018e1d583af0bf611a40318dc10db2427420e8ff1097e363409a814123660a041ad82ae811b0094046818b0c2a140a0c5c00b0a6a079400d86630b3a0234919803f0b960eac1d781e906d61ca40f186cd031507a6005853503ca0094331808d0b960d7c6a981be817f02fc02f866d1b1906fe1af81be83cb023401282a706ba0d6c6a985070b9606fe6308411237e2d445aa408d8016006c01f85cb07560ebc29a808d0cc606fc280872b03c61b3436a818b8822009c0c5909d1ea60a020dfc00b0a6a023433185cb0e62354c0cac52318c1023600d8051001602348ec8502811b002c00d85cb007e14d404680a70e61023600580250466172c12f831704ea16746f7840a803b15d46fc401b80160094119859d0036175c0ca800b10360094119801b003a02340df81d78baa1ac47a641bf846610747f8820903d1065600d800b004a08cc12f8fe1003a206c2ea86b10d3e079200dc01d0036002c1d0886d020a36ba072c42f00c3220443491071109006e046801d0b3a172c00d9233032a03940304195804a02341ad835d0a15006e2ce85cb0756023400e801b01ca01840a2c2c10dba1312072c59d001612cc20e81950bf2427419d845a803700742ce827500361b4c205401b8036142c04640e181ca0384383870d146d03864fe86ff13fd006e01285cb001608cc12f831f062e0eac1d78535011a007440d859d0bf604240ba816b1b820e84157841101c213141c58de100361012070c4b30f0a17d41c3848e811b002c01282330b3a02342eb800b004a023400e80e10a6a08cc40d859d039a176421783070022099a070c00b004a08cc0468b29003a002c40d80e0820b116459840e18a6a1674217822918c1037615185ea811b0f1c070800b004a08cc0468049031e00741d5881b0b3a1754358869f0c5610747f884bf058203740eb8281028a041206ec01d0016009404682330baa1ac440d869f0c56107406e419588460d020c7c73f1b92070a070c00b004a023400e83ab0466206c2ea86b10d3e18ac20e8ff1097e063c0a0828101bb097c7f08194811b002c01283c7003a0eac1d782330b3a172c04680dd246607340df8ff1097e12f409a86d901c22cbc84e41058d22047408241bf8b3a002c01281cd24660074211841d074242742ab845b05020bdc15d82a70d22041206ec5cb0016009400e83ab075e08cc2ce80dd1fe212fc25e82c10db2494409ac25f035a06fc31740dd8016167420e909d08b619ec3968dc1026902360058025003a0eac03186dd0db2427420e8ff1097e0504140835b004a002c00e80630dba1b6484e841d1fe20eac25f81410502097c7fa85cb0466493a031c59d0fda184481540618742023200ec00b004a08cc0308b290a020374005802504660184594859d003a176c34f81ea803b002c01280dd04660184594881b0b3a14d4031869f00220c1c6e981cd038217d4315801d00460ad40ca42698d222652031c00b004a08cc0308b2901ba14d478e86331b5e3be46a9806318c10376005802504660184594850101b9066e7a08bb481bb01840058025046616742eb802500160374020911081bb002c012823300c2066c1348b290a3603720cdc00b004a08cc40d859d00ea36bc22f84611e3242740cd42698016009411980610b3a09a42eb427f9d4a1bf4957870f147109a60058025046601845948269001600442ce911104fe37ac13a8283a2ca102a13fc2851f9a1fbc07b84d3010509a61d08a0f140a1c244f942298422242a0f3c22903ce31ea114c4eb0f5a135c67a41e7899a31e2030c00b004a08cc2ce80610d3e172c35581e703d70c1c6e981c30fda0a8c10441e78016009411980610d62172c3558159078e0eac2ce81e71f9a37bc16087ef1e3e025407580f683d30eac78f84850809079e00580250466018435885cb0d5605641428c6082b31cfc72681c281932c0c59c8ae323562cda05cd137225901861d583af00160094119881b0b3a175429a80b904be06b40df80c905e60c149198f4f005a05640f18dd31e3a189c0f585010fb6322c0308d3109ae349a0acc59d0fda1a041e982808193002c01282330baa02e40df81ad04be146c2ce83c707560ebc064815903c71b3436a909d1e9e00b404c84010d4105662ce8025001608cc1d583c70baa146c05c825f019237bc39f831b01da140428d81e31aa6148a064c7ed0bf2032491d85070e7e04d62f98c6081930324876872a81931cfc51d80c901da1e8418d8c8106760a048538c2717262c3c66640dd83c6036e3d08c2e8173167405c87ef03ae) (ReplayFast.packedGroup 6 0x2c00c801b004a009e2ce83690466439a012c0191666002c40d859d004a059474c86a90a6a08cc0dd8026804b006c00c8b330786002c40d859d004a01247568ecd16e20136428886910ca0d2c60e8c990266327a024c00b00322ccc012801b103616740248639009a33a41a9850907420e241b8865323e9013659992891d9a21a4428834b183a388c64c80f50b5d01260058b33103614d467492891d9a214444488690696326417182e710c206ec42c40258032002c40d859d06aa14d4012401b8092006c00c859d02ca013434e80639ba60186919840a809b006c2ce80190786174a024c01b0032059402486af0099012602482750032006c0b28665001616741aa8151166616a4026861f058a0e8403140498016006c0248019166616741aa83c302ca054440d8061035e372403483b719d23aa475686550a6611f47b4406996660afc2d49289110a2194434886106a20b2c4448c6d1f9a0a12030c00b00360064599859d06aa0afc0b281510b52013435783a100c21994031c9e513e6283c1a88a0c80c3188c13c8261084e416c1c5404d8016006440d8ce90cba01849444049803216747984027842a33a494481b118a1009667483a1003221b4944401b801614d400c83c3103616741d0886d19d2419200cc00b0b3a009400d80190092009c026806301ba0492031c00b0092142c40d80630dba0234034862b083a432a034c23304c61ac418b833d0d29018e00580490a16018c0fd82330d6e206c14085d50d621a7c315845903c9018e005803f0466014440d85eb0386098c03380c51076108c0cc81e2809b002c01280190092009c02685070036018c034827d014a288c04080650872109c1fc806c8103002c01280190092009c0268080814b01a413a827d004e006c028800b007e470a034c0630016009400c8049004e0134283801b04661adc40d85a90bbe02948d980690baa1ac434f862b01323eec597406980a200fc0c980a900d20e0c1278a1f144628744e981d30aca18c478b40a58016009400c8049004e0134283801b007e08cc35b8051103617ac0e18f1f0502098c0ab8067014a1754188827304d1018e005802504660064024818e804f002c00d80250466006435b80491036009c208818f0182018c05c8d8d0502050477e809903ad02e636e8143011a18ac20e8cf8811b167434f82b908b5009e013800b00360064012823306ae01246e5800b0d6e36342088d530a0201b6511868f12f9009e005802500320124280802680c7098c3588654804f002c40d80250036006403180270092354c0364027846601d4084802704c6069478c8567056e04f40734027821200fc11981c9063e0c5401386b1056e09cc09d91b280db01b4031800b003600fc02880250466435400c8049011a036c05c81a5019200b43c2838b00ca4702064c79b062222ba05cc00b004a00640248233003602340368063007e1adc164859d0822032403280b8819301440c180691c4e29641c18dbf0bf902e60648b34811b01b44fc8a230e1a2882036c00b00c6009400c80491b91018e0058019004a08cc2ce85d70016006401282331e3e17ac00d86b70756018c08480b880c70eac005801b0032009420880490466070c39f82631e3e435440d859d00c601b434f862b122210141c18b3f01ed01b6005801916c60092031c01b00160094119801900a2002c01f86b71b1a019a00cc01b001600fc0128233103614d40318b2901be023400c8dc10a1601b40fd80e506d60ce419b8105098103960058233165214d440d859d01c901b6119859d020a4194011807303821a440ee830505350066046800b0036018c01282331652167400c806d03f60496919836a80db002c012823300c62ca4046853500323c7400d803f0b3a049413e827506720cd42fe8051082203140368383035901360f3804c824b002c01282330036018c594853500323c74046850717620dac86b82a5004636bc092909d07fe0fec52c41258c4e371c81f401980160094119806316520234283801b00a200fc09281b5034e258409a815b051e008476690e110a221a4442815d0e1e0064679415b8d3e0ae418b41358016069c2ce81350d3e45941a2828e826b002c1198b2912c2069c0da83171bde07a40c5412580160094119806316520234283881b003614d401f80df0b3a3704092813504fa07ac34f909d122231844858daf056a0fec0ad41eb8016009411980631f9d06b6283815b818a296209ac00b103614d406f8125046601442ce81350d3e459484e87ed0bf20a0404c82c702b6442c2ac916a826b08240054125807e08cc13a825f026a1a7c16383151ba20472046c00b003614d4031802504662ca4046865f024a07ac1ab81ad0b3a02fc08291b320ca05040108efc835b0d5c0d641eb83d6002a104c2331f9d07ae1198b290b3a0414832802108223d6c84e869f0db207a648c8c6083bb08cc594859d020a419401181c108221764485831101b63f72092c02500c604940058357033506b601f8051046602fc033419b8466167414185d8824b002c012823300c62ca42808124831736bc33f828e826b08cc0e0831700460b1c33f8dae824b0094031859d001608cc2ec869f1652006c6a98535011a197c86a851b18c2242c957828f1bde06b418a80ed033502366e080c080c7002c29a801b004a)) (q (ReplayFast.packedGroup 6 0x377400d402587860ed40344017802e00640058ddd003a372c012805f0092318202fcdcd0786014401f91d906ca09f404b806702e605e402f84971dd22dbc1c740978366068c2e989a724f6476a024c3a108e500966e6800b078617548c685d90a5a3c2c2d0802500ca0a841c7805100923182032c49302ee126a024c0ab012e0e846318d491415006663080e10326002c2d4873f01ba01246e080188093002c06e80e50e7e064c2d48048804b1684023867c803b374400580251bba019400b801d01eb1404075c0a318c103a674a91d8803b3c7429a85d504360072015c9eb14660b5c4ef40278a02028a012c065002e009c06f802b004903663028d2e8107096c3048d40804b1cfc00581930b52184c19f8019804a0e7400c402b8e7e173c2e385350cbe09d4015861280cb374400b806501b2014404191d91aa614041b28c5104fa0ccc07481af13b903a601f806700be277206cc00b002e01946e58dcf01d2036404a40e99bba3184055837921b9036603280171b9e373400582511b96377478580d907422b1c4e78a0b1412179c6b640d9897602ac86e81c506f1020e005801700ca372c6ee8c6118a202ac04b82590241019600b802701b2014401f8083034606bc0fd81f50a0206e4074833d0302060c0328123216e0e2c03a842a8107002c072805704a205446a985010a46274c4fc89ad010637b2074c5e1057d00ae01582bf00ea0eea072cdc11b921cfc01f8051038e0db432e8665071e188c31e40d981be064c00585a901b2037637286df04ea187c32f40d98e7e01261d08018804f175429a8c610cba038200bc0dd0466175429a800b01b20f0c87381171942362c1dc8f3322420e640728357002e012401340e5846617541cc800b216a0c7c51d81b5158e35446b48ad91ab902ae0bb80aa81bf038463040178baa14d41ce8a0f1416037c00b89f281bf1c1c63040dd8466175429a918d001603641e190e7022e32846c583b91e66168424c83fd224201ec1ad835702e249f47a782c70ab20c7206cc2330baa14d406c8f1d1aa614040df40d98466175429a865d1aa614040ca40a381b2028c51886f5146903665138a230de6288205dca0b0176283206bc67d0429016e8d2805a81a3044414b40c99b82063a060cf750015026622c8098817f14a45ec40b98a0202ca05acde5064e29f405380e901d605ac90680a98e221be450040a79846048c93b40998132107a052cf211b4607f40e1408d82f638b40c0406f8c42189435d406d807e1cfc6f5905b055a019a035c0d718a1002e207800b18a5015682d91d8802f3c7400b404d8b3a01cc1e3842e809300fc0fd81a70c3646ca013c03f00d601bc75f40258e7e0e646e48dc51ead008607a8c24803b103c630801d0041008e5f681391a39008668d8c7317d90076270901317fe35346da8d4a80370e642394019941e276c50889f30cd21bc412e4017941e283450586ff18c1002e0058019002e153c89a866f0b3a2444298881b00360fdc36981cb0b1a3c84320905b1ff618aa00dc59d0a9e244489a85311ca6206c7e683a91e561c648f5834f03fa072c2109190802f00642ce800b0a62153c89a83f1105e244400b83f70da6072c2c68f2121be184a00bc0190b3a002c298854f226a0fc441782ef03ee01547f8858d1c2a437c00b86128033006401185630016007435482110d6a2ccc5b8869d0d5e0084228881b0c5610747ad8487097e006c72b8c330091006e2ce80230036014400c801d0d3a1abc005881b0c561074228856300423d6c2438145097e3fc401f8d8d1796019a00ec01900462ccc00e80251cbe0c840a39182804b00640118563001600744448027042221a4442870318c1007600c83c30016008c00d80511666378c8ec801d03be059c72f401d968e45841b2801c8047006c028800b0032008c01286a90d6a01b41b440258046006c02880190016167401280271d3248cc11981d4804f002c0138018804b008c00d8051001600fc00c881b004a059474c8535036633a40f98b4a804b002c00d80510032008c2ce802525120084026806da3b20cbc1b2404d807e0f0c1198355022e0d5c24d8499017e05c403387ab016a46ca012c00b00320f0c2ce806880470064599802500da008c3548b71011a3b34026408d8036014400c8023001600940368b3316e24764708929518a101264858e11252a31b2011c06d004a002c00d803f00322ccc2ce802302ca3a6410a8535036606ec0248ecd10a2029c440886906e2221442a886110ca0ca47da40498032008c00581651d3206ec10d851b0b3a0094599806d042a0edc03983c309fa2d2c24980ed080e012406c843f00e60bec77d84d117e501261bd8bb6804701b4012800b00320f0c2ce808d0bb6086c01181af009231b4434888905c62182024c00b042201cc48c882f03620122011c00b00320f0c00d802500da0edc046802300a200fc0e380671fa63c0424d408d801614d4036865d0103379c630406d801600641e1859d10363ab4832806988aa114c84e85d28093318c633901301a1009600584a30031006e00c8255003500762b1916109e22d1c43b82bf10ca21a44448e9f01f9006e00580190036009459983c31036064c2ce80490dd2059474c86a9246607340cd8535037633a415f836325120a9c440888510aa06c400e88608093) (ReplayFast.packedGroup 6 0x20c0188fdf072a403c5054031a3e6316a011cbb500fa008c630806b00fa315462c83cb016a2e7c01884d1015502d626580b387962dfc01880ab844e217203ecc5918aa008c630807d176902a630680aa812f00345f6407d803a0d7c356807d205a020c20381171c822ebc876822f063d007600e8c5681070034629402398a231640118c55001a02cc5ea8bed09b204c47d18b7900a201fc5fa8fdf072a0bd46ca8bdf048208ac4e3407f8796183404b402398b2008c0598bb4804731641ec8bef044e00e4630802309fa314481880a90e9632bc085807f1d822e7203fcbef044e40c43a4807f1d2634ac7ef92ab1a5d01fe3dd8a551a35008e62c80b500fe314401180b90c06183405d80ab044e020a05dcd331fbe34da041c4490996020a05cc0b3203a2fc205acc5900fe02cc5f8928d16f102ce11391f881572fd47ef82f480470034628802317da347401c858680ff31446938bef0892040401c822707b201fc7c08748801300243e940a1821e115c1e28fb901421262054d0670e922d3a053d0d31ce2043c8ce80c504ea053432d82a523261b9c73a872a814b07fc83040a18d4a0282046c4111d96280a00fc08d003d028e2068ef714a9025e5ba8b6881270e545d790b71eca15b2046c73106721ca2045c04b04e216b402583d114aa09c479481f88107040484f830280fb13f4356823c809304f415b804880db140c26a8b3680d713f408b835f0d5a484c0c28731055a031a034c3cf23e50026004821280cf0e5455240659fbe34f2015c395141500960128c7b00aa005c374806909d6019c03286090055019e0348025002e1ba40058507191e18242758a2080ab009402a8d2880cb00940058d3c80ab0094034800b1a7a01546338bf301f6019a02ac00b004a01a469e80550d6a3b443e9874b0f6201945df4069804a005c61c406780720a4202ac025177e0094033800b00aa00e493f829080cf005c012800b17b633f46788cf500720f34304836e80ab30544248d60804b009462a402b8a1201540154065878600e48188fe5043603b42ea918d21f5009600b80650dd2142401240658016009a02ac3c31a3100ae1b4834b1635009626b8a208033086c8184017803234a4012802b00321ba400b8d0700760154738929d173a314402283d7049208740c4859b076202443bf812702661cdc0498cae80ab1ba400b8d071a4e112494e801b18a100ae00c86e9002e341c5f78ca3004b009400cc6e90016005c02a801900ca39c494e8c671a7a342c0158ba080cb002c3748017003234f41e686091a1647a469840198dd2005c02a801900be4a746288e710c120f2c26b83e50fa2363c0328f05173101962cd82490bde0ec200cc6e9002e015402f80650c120f2c26b83e50fa61df400c83b118a10066362860909ae0f1c374800b046e362c00c40659ac6342202fc00b18bd015637480170016015469e8d0b19462fca02acbb500be002c374801700aa18241e584d707ca1f4c3a5808a80bf1ba400b8c3c80ab343c23a8bf8808f44ec69b402b808a0bf2012c00b18fd007601c917a80370f6c0c4859b0492087476d40198a022d9200bcdd118c2005c00d8055007e002c707801907861ad4357802b003a07fc2c690c100be1724012848b1e2a09fc0c691ce804b07fc01f85b4803b00ac00b8019003601540058e0f00ca384c17c846502a2002c051848d02e200740128a3113be27ac514828d134a18c414581028057005c00c800b04a214c42e68047004a00aa00cc01700360154005801880cb002c00b8e0f00360a1402ac06500ce07fc6d18f2100a9019e70c806c80cb00fc29885cd12c237ac39f80e880bf1d4c2eb859f0abd009604180d91a55006e630801700361ad40058e0f004a384c17c88ff014612346288c55051a009e3048c5e804b017c013801700361ad40058e0f050a379400580171c1e0a142e4821b0a62006c35a8c51004a0b542548b7114fa02a4059848d1b463824046405f804e14c400b801b0d6a002c70780691c260be405280a3091a314400e8cbd051a1bcc4e682d913e1009e00b801b0016383c01385c918c2002c70780650786017a013cc610d5e1ad40138159050a384c6e781c2804f1ad4023802700cb12241d080ba804f0a1439f806a8037005c03382330436009c298800b18c2383c03280a3050a05dc70982f9003a0a54628828d0c12006a032c2511c1e190435d86750ce623fc05381b7068e072c0324067804e019c00b4069814a0a12033c5310016383c28080a501d5017e6ef8284804f002c00b805f046617347078c61004e0a143208e190d7619d43398065816a314202fc00b002e383c02f848901e9017e6308e0f01920a12024c10901cd011e35a869d008e2dc2015c9d5138e08344f540278a021224051401d93362664379899e8033383c013401798c2002c00b853100320f0c2e986770b420ed4841823504360fc400e402580560034012402b97da482c692401d803a3d74032840718a2012401586091c6e2fba015ca33146a00ac3758f211461012671b8bf8803b04dc00e802597de482c697401d8c122fe48fc8d3c8033005c00c9083001608d410d83f118c23774628807d003618245198a350d161b14698401b97f234dc6da8d3c8033002c63080e114ba354c05c4017803200741e1802500ca45e4005801718c2)))) (q (q (ReplayFast.packedGroup 6 0x2014421832b13061b5c129812e80030f7401286e9000204dc02a8e5f00db049c08040558042009401a83cf00fa015420390891c7a1ecc3ea83e102c2339c04f8ce480ab04dc277802501f201f40108035010a01546b584970d5a1a9434c862b00da016c90b80eb044e3392036c52b00d90216228841d20f60264834814b097d01b612082651382270c21e8a5a80ab009403e83cf01da0312010c6e907ba009409b8021000204541e2807308a22ba431f8de301fa1a9434c83bb1f4e104a010c6e907ba00940008025026e0084203805506420fe427e86d31cbe2d1c04286a500d902161fc8e3f0da63a7c39483610c8a3a0c0a74055a11201f471e80ed0205008609b902d18a2009401a80890d4a1a6402a8e5f06421b4c71f8127010a00345f68021008a02ca02ac02500fa00d402a9217044e317207cc00d1a46027c692408988a213f424b849301da0ebc1d68089079e01f4062cfe50e961f4c02a83e280fb2fe404f8bf680ab403c62e402587ba0314012805507ba04dc00580c5026601f4062803501ce03e482e407d8d520f740058035022a13f479e8497080e422446387b70e763ea4184821b00fa181c2278d0e804b00946304055818a04dc1ee810900aa3182085d28101f61ad4628410987ba002c0998111176903161ee800b18be04dc06283cd0216042407380c3024a04e463083690696182452741398a2a101c82a9088824b30c4084c451022a2ba45a58407079e318484487b324b903161ee800b026e04e40628bf919ce1d6463084eb07ba002c09240c5827204dc01a9095006a2f543ac8ab7018a0424630413987ba002c62f813722c231449478bb4826f4a3462b4135952a2882099c3cd079634f2096c12d186104be21d8980824b2a1c1ee800b10e60f8410d87d302434a043a586b518d63f92088c6a902aa131c1f090f710e5042e2f285f1098e40d207ec3c5022a378c57480730b0203f41434109848e0f9a080c3cf1f46418c0808846810b10743158e830109027e30183cd223e1f446c780352122405c022832503da3f44423809f052609341258d9882070f3c01a87b30f621f548248ec0820310f48e4875681fb0f1403984a50b46045457484f11bc60d9c2c0841d064103e62688c5881ef030c4ba40f59bae0e2a075cef5203103a607f80f91839039623283dd01c9039e05e8c3081cb138c2f140e187ba183c00040dd8b362c2a06cd173076103261ee802518d903167838fa51f8502d634685251f0602d43db83a5232902e63748000816b11e47c140ad801a3472013c75b24990076344868b1a69006e1e781f0802f3fc470a8ed2800700740058003002e006c738916109e23144056802704a202d45fc84e515e902d61118e5a815b3144697928f17dd006e00e8003001602b401e8eff1ba2444462891bf0822006c0138a16803734bc6938caf1a0e113400d40ad976a000c62a91bf119902ae6e28f211b923704827404f801a3102023c6570a3e2daa00ecc5d18aa000c00e8e710dd2011c85186bd0006183c851921f18a1011e62a83cf18aa000c37489470c1e46f200ecc5d176a3154001860f0072089c90b400398c2011c01e801d078e3cfc07683a71dfe39c462a8c510006315a00ec01d09ee011c01e80ab009e011c73891bf0822315450b8c5b0c1a3172055cc55008e39c400e84f70156314c1e784f7015a1ef43e98e1718ae317c867860318b902b63f087b118ba315c610812f1f1d011e6308c55016a002c00e80b9015a2ed43ac8047079a03147e187d30f6246fc6b940c5a25634ca05cc00d17da0f3c01c875900d502b627b80ac816b317462a8bb5016a001462f40b581063f7c034c06918b502ce1e78f4a809f0e54860804f216e1b5c1ac857f0e5d02ae083845d027e02ac40840ad872a2ebc85b8423083a15342a98d5b05d64a1a00fc52f003d02ae05684be811700e42e140899cbe12940b484911d3d01b6741840a803b000400e83c71dfe3cfc738811300da315c0768c510007000c610406d800200741e38f3f01da39c46e88eff18f2330463d84c919fe310a00ec01d176901ae00691d6803b000462a801d18c2002c03683cb00d501b627e907102a901ae27e8154803b3154000800b003a34f48bb8d30808f00e4023403186320c6c119826a8003000462e40239fbe317a000cc59004600c40448c551862134435f806b026200047d18b7e80030f2c630813100fe01b40a4808b1fbe0e548a08b7315661f440008603230232e42d58f6281170f2c65a919720a101b662d8fdf0116317c80b8c3c80d701ac03f80bb1a66180c1ca806c814f00d47a8408b9fbe00f405380a480d71364035408998b200c405591e719ba3e6c5ce813107b21034224808b1a5e3f7c695851d011102ae22480ab1d6230c2055ccdd1ef6346a045c5170eb60924047407d9a823b5c624403198b200c45bf8c5507962b541e5803521221f4c3d88783048d00c662c802318aa0f2c738807d214600c4049808b1a1234cc26886b8811711241e59225081a0222018c0311a3a340c6844031881a407422483cb011600c468240898b321e6203ece7118ae3144738868d237e067a018c1db1f05008e62c8c55004600c45ea807d01122de203ec00d17da02a45ea8a0b00fe0e545fa403198b2315401884d1016501ae5cf81311f4500c662c8c550796) (q (ReplayFast.packedGroup 6 0x2ed40028023001a043c0a880c3187a008401980bd078a177c0538c59211a13b48cd81271cc211c40a94021801a30f408783c50042049c09886c1170e026c276850f04de466a010c10f1eaa008410d82b121a2004c7b54023800a008a010c3db0b3609240c48219011d00361ed8045001900160008b15000d000600080210009008e610815102522dfc01a80e72119008602080730bbe001c8578dd100a2086c62d8c530a863172000c001000b0f6c0228b7e800301cc2ef803d00024ad4003805118b630f4628800518a50006000906f236e42ba000c001007a008401182030bfe00ec63240458492003e022800f22ad01960988129179d006602283db0032455a02fcbcd1b750156276919a80a349c485c839321760fbc215404f872e494a015c4ed0a1e16048cd4001800231f2011c0011a5900860008c428037006c62b401f84a2274200dcc311cd2001a00cc74104921fea002c005217d00360008b828013000463c400780023152001c00718a50006006800107ba000c005809f1092322404f800d22821f4c3a58019001a00041ee800300160482000c0010012006c03380828037316c04f800d00720f3c3038fc30b76231c7c887d30a36086c8df815100064a048c586a90701003600480031ba22ed2004c3dd0006017c00d8009013e00341008ed51a15006e04f801b1ebe00360068c56803700243048c61013e00341e780030002139c00d8c3d0076199c03583c7175e10746a7821b079e4a2c76b401b801a00243038376801b003400d83cf01ba0082006c0030012006c303809f0002008c01e92b518a2020c006809300da34e2006c09f079e342c00684d91f61006e00180090c12181c0008c610a2a13bc3548c5b010601441ca8baf01ea108c720801e8013002400183dd00bd00260048c3d0076006a004c0650012027c03283cf0002013c02a802b00d1008604f83cf0006008468540698072000c6248fc31f221f4c10d874b25023f9435486b501f6032202ac3cf00ca013c00080550072000c6248fc31f221d643e9821b25021dec7638c6080cb30f404f80230006000401e92b5079e314427380d907bd008e61e80230002025c02ac39507ba000c00582512159008e8b18c5a801b027c0548d0a801300e49494005a4e60ec2001cc5d00120004011800300ce01a2001c02300120f3c00083dd000647cc02a8fdf000a2b740754005801200041e791f300aa003400280ac80ab48540044023801200041ee8003001a450c66d400980aa03840008071013e00240328023079e015407083dd0002000c004819707ca1f4400680991a3901961e783dd0002000c0cb83e50fa2363c05483cf07ba0004001819707ca1f5c409800d1a3e0e5412485ed0a8242da004c09f001a01f402a80e1000201fc03890d318a20024032901b0fa620fc02a80e107ba02e48d08c6080cb019468f400980fe002403ec0a500aa03840008071001a027c80d87d30fa220fc6c780a900fa02b68fd8d04815304c45c2401d98a2007463040a580aa03841e783e30fa61ec43c18d0a80ff0004038807f00ce025a03fc05517e60384062901b0fa62f7c41f807d8a4a16f2038c09f00aa316403f8c5a80b71e0c1ba840d17c9015604f805500fa139c05680a9010600045d78419007a016c05280b700e2445a02dc3cf00b630f2054c05500fa02b400080970152103403383cf227e2f7a056c561000202b405d8051072a180c1c68541049248d203ec05500fa03940598c5a81cb015462b407d87ba00040018cdf01ca01f467140b389c601f6306807c80e31f543e3840d0885016e8d48fa080ab02cc02d8bb501d20f1403984a5000220e410d800d0b2a0f3c02a90d3000203cc7ef8ce300e23122079d0d3186201c468240e9879e01cc1e284a50b2a000462880831fbe316c1128054818b02cc5ea40558c1a015202dc0b3176a03cc86980c519ce0f3c628800d1a4a166407484e7044a016c6a083df101636da079c0c501d7339c0388d0e81d30f1403984510776000402890d3007a02941ca8baf216e144c2d3861f096e03a407a849281d313bc2598c6106d244c451d40c5818a002600490d3044a3142062c009000200f41018c3c801309243018597223e00247e840b380020f74001409f87ba00040018c308133003468f80898b322b9a003cc59000e3082018c277006102162a78ee1169a109a03ec1ef07d101c6924878280db08748a540559f2a36da012c02517522e5c0788b8c804b03a40798b94804304c426c887320a2086c3e9810b1fd900065bf802500020f3c01a8c5d01c2424485e83e30a4a1f446c78045064a07b442382451fa100060008c61004a008462e860f01ce07b2010c13708a20094010805500e60f1408a8ae901fa378c1dd84070d663a0c84483f90f5e3aec6c78127200101560128137000231842788c5d0c1e015408b81ed016e01b40be405598c2317411f8beb09ca270a010c13709e20004630802509ca04d2000c02500020f7405c40018002101c84487b900e2008401a80e71d9d000609b84ef08a20f740108001078a01cc24986a500aa0c842528e83083a04b202ac13708a200041e284ef09261a64352849502323ee424f83dd004a008403986e9001a03e404283bb01ce030c315825116e225ec4be80f712f214342898973074225fc2b081d30a8e) (ReplayFast.packedGroup 6 0x5c3418009003e0eec455889d250604a41058c26803f1a5c005859d0c52118c1ff927117921c5c034400980520524348811d0186007c1078a3d14d21c8447f843d0011007e094813100ca007c662401780520064001800b077e167400685d3015206f429681b3035602e41dd80b700a20e7c00b82ef070a00b42018463013a19e403540b9805205242088691023a22cc455889d11424a0c8798cca816f0eec05b8ac100ee1b342318403005a40f40f08ace816f49c421590b88167394410740a980520064001800b077e167420480a880872b0403b8fcc8033000c0058e670032000c00583bf0b3a00a40a480430236028405980b506d20144034893b0776122c03e85d30aa2404205ac3911b7902ce00180290032010c08d80a10292030c00583bf0b3a0da41a5805100d248dc49d83bb00fa11f4058c383005502ae00583bf0b3a0eec245807d0906023e90c806c8087002c1df859d0d6a439c2e9823300a201a475b8043011e15e42fa85f700fa0c342a2408f9d6e052491b916d00c6023c24080a9861a0eea047c93b22da0eec229807d0aaa0e147b2853b005a194404e827d1762423a00cc003001600642b184ed1c150066001859d00160efc0148149011e046c05580a106d20d2c05483bb01620064245800d21b6174a058c45500160efc2ce809b0ba611fc034409b81362b02050c00b077e059435484f9014102ae08d81490b3a002c1df8fdf24e20e4c85c8ff323fe15540608369069602a41dd848b19d23f5c51d8bc5185e2c9464840a9915230a4461408f8006002c1df808f096a1674873823300160efc35a85d322da2b0403b8eb70dc5028624c849720420fec209409b8dc601f413d8df0811f1674873823300160efc35a85d31fbe49c41c990b90aae3fcc8ff85550a76188c7eb842700d70d0c7c440298036026c01480030b3a002c1df80750776115c223806b019a027c050808f1f362e1a047c0ff09be167400583bf00ea0eec223808e8143027c07f800300160efc2d48001215e41fc11a80a1014f3e1401d81a081433dec629409f813e000c005907f19063dec638408f82623a443ef83d91b1e1f141b9808e8053000c014809b0142137c62880c30b3a002c1df80750776115c22f806b046e2d2400691bf000a141484c8a568143167400583bf00ea0eec22b806b013f2e7c0538d308137027c001859d00160efc03a83bb08ae01ac04d409f8006167400583bf00ea0eec22b8c568053000c2ce800b077e01d41dd845700d6027c0148c50813f315c04dd1bf18b21fa45da40978a0a01a2048c3931ddd017e05b8163001101661b481d10fea1b4c2799077098613041ff8a851db101561c8854f24823b8404b83f4805725dc4fb843313e900265218ab102be29b2001c00118be026c001800901220f1400280c300be001c276907d00562dfc6108c53006a04a402c402b89da0c341e284a50b46043c015850f00aa0d9c325828707fa2b44095853d18c2034417f84e91496291c52f8a61033a343202fc00316fe317402f8c5a8137000c5bf80a718b1000e0048091078a001c58a906f215e046462d800309da398c63090d9069608ec274865700fe2c72001c0090122001c837811918a241fc85480028013315c04d8009176a3174003830109be0f048378b1520fe03b404f90c718a21a34541847a813f41bc076809f18a2043465a8cad0132329204dcf9b16fd02662cc851d007608840c482171d71025e1d6922e804f1b4c2798026812300245da40838da613cc731902b07ea0eac1d687ed1dda0e4c2fa80b1151d008e3058022804f110470b83b50f86009c260404f8ad217d2004cc5d00123d0c62d4009800e0024027839700363f7c1f780988013001c027808300123d0c5d14083877a399c920800917422e6c1138e1e809f3d7c62b401f95e62e3a00dc00118bd00661cb83ec801302f40ec400581ce2dfa000c001012e30c2000c01f0002006400d8bb5009e00246e88004801316a45cf803d22220022027c01f0036315c00f8bb5000200140878f3c80370f6c02780831fca1d246c782490036023a041c0ef1841013e000804f1c7a101c8df83b3251e3142027c2490bbe0944003801f0002006407680fb18a22dfc62b908b0766482c27c84ed043631847bc8c590d8a04c455780d524e2026200dc129184100261ed8c51001232c46c385b30b360924159812901e2086c0c48ee5012202cc3c0400198ba02a40418001000e013c00d402b89da434c1e2810f014200aa041cc570152001c00c808301da41bc5bf408387b6165c8df80a9000e006476f808316fe42bc10d823118a202ac62c408387b646fc2cb8edf09be026c003801916fe42bc837821b010631440868b571949020e04180ab1a1502ce3b280d28157137c3df87e7101e16fc4138c60815331749558bb4813331645a28c5280372dfc00cc0190132006a052c45f08c242747dd409fa44a2bba04dc4ab233d02669108f8a812f025c00fc465082210342ef8249003d024e06584650125025e0a8801a81271af49128b58810708ac05a407f807e02aa03ec3b507d500360068fce80e33edc005406d9f96002a035c00d0ad501a6893800a80cf36c400540519b26002a023c0bf22f9011670d917c80670e4c50140238d0e011c28f877b16d9008688c8c52801b0efc00540058036))) (q (q (ReplayFast.packedGroup 6 0x14942e083a50fc9007601e906f012205d48404019800e000c7348c56802f031c0bd40158002001c00180411caa10441e08e6b156a1af400e91bf143100060038003002a13d40008bb50032005c6918df7004e00fa00bc019003e005c00184f5006a1ee43e18f8b1ae634741ea8b230e821d1a00fcdf718a5006662e80030032005c3dc8dbb1f160154699401989ea006200ac001176a005462e80170f86008462c401580022ed402b8007003e008c6868ec9002a34fa011c01f006a000c7618d0b004634242068f8b14ca132422487af0fca16c4918402389f60ef483e922512da1ce200fcc5d0006007c00b87b91b763e2c30e8d331a62146c1c890f10a9e0f642c78227010a014c2c587fd03fa188c0e582431e1a198200fc4fb00330ef483e80170f7236ec62d4017806a47ba00ac3910032007c0424001802a000400b8ba4803f188c77140198722155c2a7858f1b42162a00bc015002e00048fe4017802a2de4000c0070046000400f80190072000c01984f5002e00fa00fc0010006001c74083930119000600380030046011400f8abd1cd20e5c01480390002281c2928d0b015a028c6844029800e008c022801f00062af4014401f80324894001861d0f5e1ed43dd8db3003e13d400b8c6100560f54025837f08323fd402380991a6639b465a40479a1239b4652402b9a0a348468e822d0d0e00aa00fd2250c3a1ebc3dd801f0c3a1ebc68f80891a39011600180071d023f7c1c980cb244a10448df8b2c80472fdc0018007008e2af40018007008e005c022801917ce032c02d87af0f7639f41d6805d0bee150424e8be1180630040118c04808f001c001804517be2fb46818bf2808b3a047ef8393148900565bf8015176900fe01c80031a4634d463083d50096103472384dd0f5e3db43dd87f3196d00ce6918d35014634ea015c60b0115005662e803f0006001c015920f072e3f7c0ff8abd1cf2005492c85930053146c30e87af0f7600a2015c0070032000c20891bf1ae61ebc3da87bb0f9236cc019802909ea020c03f8c6118a60f54025837f08323fd421b8c571cda45d465a402998a6007e52a8c58803339a40014017a41e020a007c075014a1612001c0031861002600583bf0b3a01c418985d2800b1674021818704660032001c01b0006167400583bf001201cc1dd8029002e11443428411000a047c11b8b49215e030c023800d001601c42ce83bf00e60eec060800f0bea041401240058006167400583bf001201cc1dd801708a210443428257005241bc06180050032007c01586410d7608dc022402b8016167403983bf0d0a095c1dd800f1f121fb42fa8e1b0a9e01c411b8061049e0d2c13e84290055007e005859d00e60efc34282571c36432200cc00b077e16745a4907909e61b4c7bb80590afa1cba002c00b20de030c79e859d077e01cc1dd845108220064060801f001e17d40128071046e018400240258c923622007c4b1001d007e005906f0b3a0efc03983bb08a2003411b8059000b0d2c05780048033002c837859d20f213cc369839f0bea01942aa86a30099005e001859d00160efc0048073077600a400b801f0032047c11b8b4900e2141403e857900d900662ce800b077e01cc00c83ba803f0024001800b002e4524061859d077e01cc1dd804f0822007c282807d016a01b42be829914b1007e0018009002e002c8a480c3009e104401481490b3a0efc03983bb1692009400f86c708c60ffc02f8a3d14d610cc534405f8052394200fc0030012005c00591490186013c5a480250b3a0efc03983bb088e007c02f806d0e363972012c0090006002c00b91490b3a0efc03983bb088e00a4012405f8006002400b800b2292030c027841100520524059404f8b3a002c1df80730776114c050807d016a1094027848b090610c4036404f8b3a43242bc8050802f000c2ce800b077e002403983bb0052013c2088017023e08dc5a48071215e003428280c100fa010c061808e802f013c20880290292000c2ce800b077e002403983bb088e3cf483784090186081c03890c9046e12dc2318915002e00960128f9b013d005e00b872111fe017a027c0030b3a002c1df800900e60eec00c80030012013c061859d00e60284060806b091602ac1cf806c80d7167429f80a100160d2c1df8073077611540318f3d00fa4324288853b0136193c0588050800b030c0028a3e809f167400583bf00e60eec8378019890201a2007c4b914b1002601480190d220474001800b077e1674004806b013a003c0618097014e368c47f8e5700be014449d857d009d017e0a98a3d00be299a053c00b077e16742e9858300a1025e0018019005204743488097001102760018029001201ac06080190d22047404bc00b077e16740348097109a0eea04bc411095e264a035cb4300150196005859d0bea0efc2e9872d0e5215e41538670801300640018009012d00b60d483ba802f083c0678cca8013005c06180090052052400c84110d22047400180690e4202ca007d14900150026004800300160efc2ce85d3002e01440618029029200642088691023a000c00583bf0b3a160c2bc801f041e17dc1d181290262090c0078b8e803f000c2988029029210442d480010b06083c0948131014e331200bc00300164524004c029029200642088691023a000c00583bf0b3a) (ReplayFast.packedGroup 5 0xa02007c00b077e167427a84ff1bbe15dc03e400985ba0182003c3311f110016000800b0006451c0008005000e014400583bf0b3a15f42c1913512223cac2e940078002014400a800f000600040028007002e01a40bb80030002001c00a8005001e005c076800b077e167423284c7003201c4004821b024601d41dd8447237e40245da40198af201f448883bb1f9a020200bc00b0b3a02d42328411077e005c16e8dd32466189c144842500ea22b406d840d126e24bc37f8932802f37bc00583bf096a1674008800d0ba614c429785790bee244411c8031049d00467e68037002d003e000859d00c20004005859d000a005405a828515b631da002c00100160efc2ce800708ca0054060800f000a174c0088fcd04ea09ec03889110aba01bc119820500121a0c10d8069098e15cc00c800300924422008c001000e0054060800f00160efc2ce8465000a174c3418071179201bc1858f890fda093c1198e290012086c0018069098e15cc0088019888e10343f2803b039d004623284110776012406d840d1212007a002c00b077e16740c38005158201dc0218193051200340dd81b30031003e00080150182001c232800b077e1674842800f002201c42e9821b1f9a1fbc0b64011801e000c000800b077e421400a80c1000e1194208859d0a36008400686830cde3f3401b82dd0c9209f413a89110fde031c2aa80250c5600440bd80ed1cca00a2010c00f0002002c1df9085002a030400384650b9a3abc06f85cd00160efc2ce8dd3246645b41448de9032608cc00c400f8002167403080150002002c1df859d001e1fb47c490850182093c3f78095050a3252007c0210002167400585f50fda3e2400183bf210a001c23285cd004a003c013812300c2008a013c021000200542ce80030d3e00ac0318026805700042ce800b004217d401285cd077e4214008869f213a146c34187ed1f120054060800708ca10440768311049e09f413a87ef018e00a60e0806707fe2964263847a804f167400583bf210a1fb47c480239c4e093c00bc27d04ea005a010c0010b3a0054060806100f5007e58c8b5d0df62d6a00ac003002a0002003c00718ad006603a812301ae308c45d88b3114e22dc451826d0dfe4aca00acb110015001e00180011cd2002a000cc5d0032001c00083c1000639ac010801500462c5473f83f3098e103403c80270076007c3f2822b0892319a013c079081a30fc01380ed1f5a2df2013cfff005e313c2e28c468047001c0008003078239ac00a801908ca1044010840d0125008600080070782000c0898087043624d4017801908ca005473591bf18c21a1c26e8c3d003f)) (q (ReplayFast.packedGroup 2 0x1a400385d3001e0032003c00b253a39a48aa8e7f00e60efc2ce84b7122a06440168b17020e3bfc009800901c600441608006801b002c1df859d00e60eec73f915500fa4a74734806900a2374400685d31e5e14442bc853b22da061c204862300c6064400e817f162e041c757801301c60b040b7813b055e) (ReplayFast.packedGroup 0 0x36000400583bf0b3a000c00280730776))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25043 : (runProg 6 (evenMask 217) (s25043,get4 s25043 0) p25043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h71 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u25 := (R (R (R (R Z6185 u10 10) u24 24) u74 74) u88 88)
  have u89 := (R (R (R (R Z6186 u10 10) u24 24) u74 74) u88 88)
  have u59 := (R (R (R (R Z6187 u10 10) u24 24) u74 74) u88 88)
  have u123 := (R (R (R (R Z6188 u10 10) u24 24) u74 74) u88 88)
  have u7 := (R (R (R (R (R Z7041 u10 10) u24 24) u71 71) u74 74) u88 88)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s25043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1035,(R (R Z4858 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u121 Z2106 121),Z7003,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2861⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5094,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2359,(R (R Z7271 u10 10) u74 74),Z2359,Z2359⟩,Z3155⟩,⟨⟨Z691,(R Z4500 u120 120),Z691,Z691⟩,⟨Z1536,(R Z5608 u36 36),Z1536,Z1536⟩,⟨(R Z2482 u108 108),Z7485,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3276⟩,⟨⟨(R Z827 u72 72),(R (R Z4748 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6755 u10 10) u74 74),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2683,Z3522⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1102 21),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2211,(R (R (R (R Z7176 u10 10) u24 24) u74 74) u88 88),Z2211,Z2211⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z531 27),Z4126,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z5199,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z7303,Z2388,Z2388⟩,Z3194⟩,⟨⟨Z721,(R Z4560 u36 36),Z721,Z721⟩,⟨(R u27 Z1554 27),Z5737,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2556,(R (R Z7656 u24 24) u88 88),Z2556,Z2556⟩,Z3302⟩,⟨⟨Z908,(R (R (R Z4774 u8 8) u36 36) u72 72),Z908,Z908⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z6824 u24 24) u88 88),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u101 Z2734 101),Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z4914,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2242 44),(R (R Z7206 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z608,Z4204,Z608,Z608⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5373 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2432 u103 103),Z7372,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3210⟩,⟨⟨Z757,Z4652,Z757,Z757⟩,⟨(R u91 Z1596 91),(R Z5776 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,(R (R Z7683 u24 24) u88 88),Z2594,Z2594⟩,Z3351⟩,⟨⟨Z930,(R (R Z4804 u8 8) u72 72),Z930,Z930⟩,⟨(R u101 Z1935 101),(R (R Z6913 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R Z2778 u38 38),Z3647⟩⟩,⟨⟨⟨Z181,(R (R Z3998 u8 8) u72 72),Z181,Z181⟩,⟨Z1348,(R Z5038 u120 120),Z1348,Z1348⟩,⟨(R u101 Z2322 101),(R (R (R (R Z7237 u10 10) u24 24) u74 74) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z656,Z4342,Z656,Z656⟩,⟨Z1512,(R Z5465 u36 36),Z1512,Z1512⟩,⟨Z2449,(R (R Z7429 u24 24) u88 88),Z2449,Z2449⟩,(R Z3259 u123 123)⟩,⟨⟨Z790,(R Z4710 u120 120),Z790,Z790⟩,⟨Z1651,(R Z5847 u120 120),Z1651,Z1651⟩,⟨Z2647,Z7835,Z2647,Z2647⟩,Z3443⟩,⟨⟨(R u91 Z982 91),(R (R Z4836 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6950,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2808,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z7011,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,Z2867⟩,⟨⟨Z298,(R (R Z4042 u8 8) u72 72),Z298,Z298⟩,⟨(R u27 Z1397 27),Z5115,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,(R (R Z7281 u10 10) u74 74),Z2368,Z2368⟩,Z3173⟩,⟨⟨Z700,Z4518,Z700,Z700⟩,⟨Z1540,Z5661,Z1540,Z1540⟩,⟨(R Z2486 u108 108),(R (R Z7506 u24 24) u88 88),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3280⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4755 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1812 u103 103),(R (R Z6761 u10 10) u74 74),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2693,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1112,Z1112⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7183 u10 10) u74 74),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z548 91),Z4146,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),Z5217,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z7312,Z2401,Z2401⟩,Z3198⟩,⟨⟨(R u7 Z726 7),(R Z4588 u36 36),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u27 Z1565 27),Z5751,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2568,(R (R Z7662 u24 24) u88 88),Z2568,Z2568⟩,(R Z3311 u120 120)⟩,⟨⟨Z914,(R (R Z4787 u8 8) u72 72),Z914,Z914⟩,⟨(R u101 Z1890 101),Z6833,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2753,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3974 u8 8) u72 72),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4981 u36 36),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u37 Z2278 37),(R (R Z7211 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z616 u108 108),(R Z4240 u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1500,(R (R Z5378 u36 36) u120 120),Z1500,Z1500⟩,⟨(R u44 Z2436 44),Z7385,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z772 u71 71),Z4664,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1606,(R (R Z5785 u36 36) u120 120),Z1606,Z1606⟩,⟨(R Z2619 u59 59),Z7728,(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3372⟩,⟨⟨Z934,(R (R Z4810 u8 8) u72 72),Z934,Z934⟩,⟨(R u37 Z1959 37),(R (R Z6920 u24 24) u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2788,Z3665⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4006 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5064,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2336,(R (R Z7244 u10 10) u74 74),Z2336,Z2336⟩,(R u57 Z3106 57)⟩,⟨⟨Z669,Z4360,Z669,Z669⟩,⟨Z1516,(R Z5472 u36 36),Z1516,Z1516⟩,⟨(R u44 Z2454 44),Z7438,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3264⟩,⟨⟨Z806,Z4722,Z806,Z806⟩,⟨(R Z1656 u88 88),Z5851,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2652,Z7845,Z2652,Z2652⟩,Z3452⟩,⟨⟨Z1005,(R (R Z4842 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6956,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2815,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7026,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,Z2876⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z4052,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u27 Z1401 27),Z5136,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2375,(R (R Z7286 u10 10) u74 74),Z2375,Z2375⟩,Z3181⟩,⟨⟨Z707,(R Z4538 u120 120),Z707,Z707⟩,⟨Z1545,(R Z5710 u36 36),Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z7518,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3284⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4759 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1850,Z6775,Z1850,Z1850⟩,(R Z2698 u120 120),Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1138,Z1138⟩,⟨(R u44 Z2226 44),(R (R (R (R Z7190 u10 10) u24 24) u74 74) u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z557 91),Z4164,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨Z2411,(R (R Z7337 u24 24) u88 88),Z2411,Z2411⟩,Z3202⟩,⟨⟨(R u7 Z733 7),(R Z4608 u120 120),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u27 Z1572 27),(R Z5758 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2580,(R (R Z7673 u24 24) u88 88),Z2580,Z2580⟩,(R Z3316 u120 120)⟩,⟨⟨Z921,(R (R (R Z4795 u8 8) u72 72) u120 120),Z921,Z921⟩,⟨(R u101 Z1898 101),(R (R Z6902 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2762,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3982 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z5015 u36 36),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u101 Z2304 101),(R (R (R (R Z7227 u10 10) u24 24) u74 74) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z621,Z4272,Z621,Z621⟩,⟨Z1504,Z5432,Z1504,Z1504⟩,⟨(R u44 Z2440 44),(R (R Z7399 u24 24) u88 88),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3241⟩,⟨⟨Z777,(R Z4680 u120 120),Z777,Z777⟩,⟨Z1629,(R Z5798 u120 120),Z1629,Z1629⟩,⟨Z2627,Z7793,Z2627,Z2627⟩,Z3378⟩,⟨⟨(R u27 Z945 27),(R (R Z4817 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1969 37),Z6928,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2799,Z3689⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4016 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1371 27),Z5079,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2348,(R (R Z7259 u10 10) u74 74),Z2348,Z2348⟩,(R u121 Z3136 121)⟩,⟨⟨Z674,Z4428,Z674,Z674⟩,⟨Z1520,(R Z5504 u120 120),Z1520,Z1520⟩,⟨Z2465,Z7463,Z2465,Z2465⟩,Z3268⟩,⟨⟨Z813,Z4732,Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5870 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2660,Z3495⟩,⟨⟨(R Z1014 u24 24),(R (R Z4848 u8 8) u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R Z6976 u24 24) u88 88),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,Z2847,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4874 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2170,Z7031,Z2170,Z2170⟩,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z447 65),(R Z4108 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1420,Z5162,Z1420,Z1420⟩,⟨Z2379,Z7296,Z2379,Z2379⟩,Z3187⟩,⟨⟨Z717,Z4546,Z717,Z717⟩,⟨Z1549,Z5722,Z1549,Z1549⟩,⟨Z2537,(R (R Z7640 u24 24) u88 88),Z2537,Z2537⟩,Z3294⟩,⟨⟨Z896,(R (R (R Z4764 u8 8) u72 72) u120 120),Z896,Z896⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z6794 u24 24) u88 88),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u37 (R u21 Z2710 21) 37),Z3587⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3879,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z4902 u8 8) u72 72),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2233 44),(R (R Z7197 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u44 Z574 44),Z4180,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1477,(R Z5342 u36 36),Z1477,Z1477⟩,⟨Z2420,(R (R Z7341 u24 24) u88 88),Z2420,Z2420⟩,Z3206⟩,⟨⟨Z747,Z4616,Z747,Z747⟩,⟨(R u91 Z1586 91),(R Z5771 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2590 u98 98),(R (R Z7678 u24 24) u88 88),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3322⟩,⟨⟨Z926,(R (R Z4800 u8 8) u72 72),Z926,Z926⟩,⟨(R u101 Z1903 101),(R (R Z6908 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2771,Z3641⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3990 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1329 u25 25),Z5026,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7233 u10 10) u24 24) u74 74) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z643 u5 5),Z4312,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1508,(R Z5460 u120 120),Z1508,Z1508⟩,⟨Z2444,Z7410,Z2444,Z2444⟩,Z3251⟩,⟨⟨Z783,(R Z4696 u120 120),Z783,Z783⟩,⟨Z1642,Z5805,Z1642,Z1642⟩,⟨(R Z2641 u123 123),Z7808,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3385⟩,⟨⟨(R u91 Z973 91),(R (R Z4827 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6940,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R Z2803 u120 120),Z3696⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4024 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z5089,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),(R (R Z7266 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z681,Z4460,Z681,Z681⟩,⟨Z1530,Z5591,Z1530,Z1530⟩,⟨Z2475,Z7476,Z2475,Z2475⟩,Z3272⟩,⟨⟨Z822,(R (R (R Z4741 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z6719 u24 24) u88 88),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,Z2676,Z3512⟩,⟨⟨Z1025,(R (R Z4852 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u121 Z2093 121),(R (R Z6980 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z2856 u103 103) u120 120),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1036 u88 88),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2109 121),Z7005,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2862⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1394,Z5095,Z1394,Z1394⟩,⟨Z2361,(R (R Z7278 u10 10) u74 74),Z2361,Z2361⟩,Z3158⟩,⟨⟨(R Z694 u10 10),Z4506,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1537,(R Z5610 u36 36),Z1537,Z1537⟩,⟨(R Z2483 u108 108),(R (R Z7501 u24 24) u88 88),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3277⟩,⟨⟨(R Z828 u72 72),(R (R Z4750 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1799,(R (R Z6756 u10 10) u74 74),Z1799,Z1799⟩,Z2687,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1103 21),(R (R Z4886 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2214,(R (R Z7177 u10 10) u74 74),Z2214,Z2214⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z541 91),Z4138,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),Z5201,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z7304,Z2389,Z2389⟩,Z3195⟩,⟨⟨(R Z722 u74 74),(R Z4564 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1558 27),(R Z5747 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2557 34),(R (R Z7657 u24 24) u88 88),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3303⟩,⟨⟨Z910,(R (R Z4777 u8 8) u72 72),Z910,Z910⟩,⟨(R u37 Z1879 37),(R (R Z6825 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 Z2738 101),Z3613⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3884,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1148,Z4930,Z1148,Z1148⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7207 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4210,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1496 u89 89),(R Z5375 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2433 u103 103),Z7373,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3211⟩,⟨⟨Z760,(R Z4658 u120 120),Z760,Z760⟩,⟨(R u91 Z1597 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2600,(R (R Z7685 u24 24) u88 88),Z2600,Z2600⟩,Z3352⟩,⟨⟨Z931,(R (R Z4806 u8 8) u72 72),Z931,Z931⟩,⟨(R u101 Z1939 101),(R (R Z6915 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2779 u38 38),Z3651⟩⟩,⟨⟨⟨Z182,(R (R Z4000 u8 8) u72 72),Z182,Z182⟩,⟨Z1351,Z5039,Z1351,Z1351⟩,⟨Z2325,(R (R Z7240 u10 10) u74 74),Z2325,Z2325⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z665,Z4344,Z665,Z665⟩,⟨Z1513,(R Z5466 u36 36),Z1513,Z1513⟩,⟨Z2450,(R (R Z7430 u24 24) u88 88),Z2450,Z2450⟩,(R Z3260 u123 123)⟩,⟨⟨Z796,(R Z4712 u120 120),Z796,Z796⟩,⟨(R Z1653 u88 88),(R Z5848 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2648,Z7836,Z2648,Z2648⟩,Z3445⟩,⟨⟨Z989,(R (R Z4838 u8 8) u72 72),Z989,Z989⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6951,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2810,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1041 u88 88),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u34 Z2122 34),Z7012,(R u34 Z2122 34),(R u34 Z2122 34)⟩,Z2870⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R Z4044 u8 8) u72 72),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u27 Z1398 27),Z5116,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2369,(R (R Z7282 u10 10) u74 74),Z2369,Z2369⟩,Z3174⟩,⟨⟨Z701,Z4526,Z701,Z701⟩,⟨Z1541,Z5677,Z1541,Z1541⟩,⟨(R Z2487 u108 108),(R (R Z7507 u24 24) u88 88),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3281⟩,⟨⟨(R u65 Z859 65),(R (R Z4756 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1813 u103 103),Z6768,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2694 u120 120),Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,(R (R Z4891 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7185 u10 10) u74 74),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u91 Z550 91),Z4154,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),(R Z5218 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,Z7315,Z2404,Z2404⟩,Z3199⟩,⟨⟨Z728,Z4592,Z728,Z728⟩,⟨(R u27 Z1566 27),(R Z5754 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2571,(R (R Z7663 u24 24) u88 88),Z2571,Z2571⟩,(R Z3312 u120 120)⟩,⟨⟨Z916,(R (R (R Z4789 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨(R u101 Z1891 101),Z6835,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2754,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3976 u8 8) u72 72),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1167 7),Z4984,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u37 Z2284 37),(R (R Z7212 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4246,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1501,(R Z5379 u36 36),Z1501,Z1501⟩,⟨Z2437,Z7388,Z2437,Z2437⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z774 u71 71),Z4668,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1622,(R Z5787 u36 36),Z1622,Z1622⟩,⟨Z2621,Z7770,Z2621,Z2621⟩,Z3373⟩,⟨⟨Z935,(R (R Z4811 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 Z1960 37),Z6921,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2796,Z3666⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4008 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5065,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2341,(R (R Z7246 u10 10) u74 74),Z2341,Z2341⟩,(R u57 Z3112 57)⟩,⟨⟨Z670,Z4364,Z670,Z670⟩,⟨Z1517,Z5474,Z1517,Z1517⟩,⟨Z2455,Z7439,Z2455,Z2455⟩,Z3265⟩,⟨⟨Z807,Z4724,Z807,Z807⟩,⟨(R Z1657 u88 88),(R Z5857 u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2654,Z7850,Z2654,Z2654⟩,Z3456⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2048,(R (R Z6971 u24 24) u88 88),Z2048,Z2048⟩,Z2824,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4869 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7027,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R Z2881 u24 24)⟩,⟨⟨Z406,(R Z4084 u36 36),Z406,Z406⟩,⟨(R u27 Z1402 27),Z5141,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,(R (R Z7287 u10 10) u74 74),Z2376,Z2376⟩,Z3182⟩,⟨⟨Z711,(R Z4540 u120 120),Z711,Z711⟩,⟨Z1546,(R (R Z5713 u36 36) u120 120),Z1546,Z1546⟩,⟨(R u121 Z2525 121),Z7540,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3289⟩,⟨⟨Z883,(R (R Z4760 u8 8) u72 72),Z883,Z883⟩,⟨Z1851,Z6778,Z1851,Z1851⟩,(R Z2699 u120 120),Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1139,Z1139⟩,⟨(R u44 Z2227 44),(R (R Z7191 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z558 91),(R Z4174 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1455 21),(R (R Z5273 u36 36) u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2414,(R (R Z7338 u24 24) u88 88),Z2414,Z2414⟩,Z3203⟩,⟨⟨(R u7 Z739 7),Z4610,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1580 91),(R Z5760 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2582,(R (R Z7674 u24 24) u88 88),Z2582,Z2582⟩,Z3317⟩,⟨⟨Z922,(R (R Z4796 u8 8) u72 72),Z922,Z922⟩,⟨(R u101 Z1899 101),(R (R Z6903 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2764,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3984 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R Z5017 u36 36) u120 120),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R (R (R (R Z7229 u10 10) u24 24) u74 74) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z639 u5 5),(R Z4300 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1505,Z5441,Z1505,Z1505⟩,⟨(R u44 Z2441 44),Z7400,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3245⟩,⟨⟨Z778,Z4684,Z778,Z778⟩,⟨(R Z1631 u24 24),Z5799,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2630,Z7803,Z2630,Z2630⟩,Z3380⟩,⟨⟨(R u27 Z954 27),(R (R Z4819 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),Z6932,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2800 u120 120),Z3690⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4018 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5082,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2350 u38 38),(R (R Z7260 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z675,Z4436,Z675,Z675⟩,⟨Z1527,(R Z5505 u120 120),Z1527,Z1527⟩,⟨Z2469,Z7467,Z2469,Z2469⟩,Z3269⟩,⟨⟨Z815,(R (R Z4737 u8 8) u72 72),Z815,Z815⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5871 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2662,Z3508⟩,⟨⟨(R Z1015 u24 24),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R Z6977 u24 24) u88 88),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,Z2850,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z4876 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u44 Z2175 44),Z7033,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1421 91),(R Z5179 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,Z7299,Z2380,Z2380⟩,Z3188⟩,⟨⟨(R Z718 u74 74),Z4548,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1550,(R Z5734 u120 120),Z1550,Z1550⟩,⟨Z2541,(R (R Z7652 u24 24) u88 88),Z2541,Z2541⟩,Z3296⟩,⟨⟨Z898,(R (R Z4765 u8 8) u72 72),Z898,Z898⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z6820 u24 24) u88 88),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u37 (R u21 Z2716 21) 37),Z3589⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3880,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z4903 u8 8) u72 72),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 Z2235 44),(R (R Z7198 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z582,Z4182,Z582,Z582⟩,⟨Z1483,(R Z5353 u36 36),Z1483,Z1483⟩,⟨Z2427,Z7347,Z2427,Z2427⟩,Z3207⟩,⟨⟨Z751,Z4618,Z751,Z751⟩,⟨(R u91 Z1590 91),(R Z5772 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2591 u98 98),(R (R Z7679 u24 24) u88 88),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3326⟩,⟨⟨Z927,(R (R Z4801 u8 8) u72 72),Z927,Z927⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z6909 u10 10) u74 74),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R Z2774 u38 38),Z3642⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z3992 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5029,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7234 u10 10) u24 24) u74 74) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3096⟩,⟨⟨Z647,Z4320,Z647,Z647⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨(R u44 Z2446 44),(R (R Z7425 u24 24) u88 88),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3252⟩,⟨⟨Z784,Z4700,Z784,Z784⟩,⟨Z1644,(R Z5811 u120 120),Z1644,Z1644⟩,⟨(R Z2642 u123 123),Z7811,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3390⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6941,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,Z2804,Z3727⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),Z5090,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R (R Z7267 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z685,Z4464,Z685,Z685⟩,⟨Z1531,Z5596,Z1531,Z1531⟩,⟨Z2476,Z7478,Z2476,Z2476⟩,Z3273⟩,⟨⟨(R Z824 u72 72),(R (R Z4742 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6730,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2677,Z3517⟩,⟨⟨Z1029,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1029,Z1029⟩,⟨(R u121 Z2096 121),Z6986,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z2857 u103 103) u120 120),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2112,Z7008,Z2112,Z2112⟩,Z2864⟩,⟨⟨(R Z296 u72 72),(R (R Z4038 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u27 Z1395 27),Z5100,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2366,(R (R Z7279 u10 10) u74 74),Z2366,Z2366⟩,Z3160⟩,⟨⟨(R Z696 u10 10),Z4512,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1538,Z5636,Z1538,Z1538⟩,⟨(R Z2484 u108 108),(R (R Z7503 u24 24) u88 88),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3278⟩,⟨⟨(R Z829 u72 72),(R (R Z4752 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1801,(R (R Z6758 u10 10) u74 74),Z1801,Z1801⟩,Z2688,Z3525⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1104 21),(R (R Z4887 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7179 u10 10) u74 74),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z544 91),Z4140,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),Z5211,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,(R (R Z7308 u24 24) u88 88),Z2392,Z2392⟩,Z3196⟩,⟨⟨(R Z723 u74 74),(R (R Z4576 u36 36) u120 120),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1559 27),(R Z5749 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u34 Z2560 34),(R (R Z7658 u24 24) u88 88),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3306⟩,⟨⟨Z911,(R (R (R Z4780 u8 8) u72 72) u120 120),Z911,Z911⟩,⟨(R u37 Z1885 37),(R (R Z6826 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 Z2740 101),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4956 u36 36),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7209 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4220,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5376 u36 36),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2434 u103 103),Z7383,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3219⟩,⟨⟨Z763,(R Z4660 u120 120),Z763,Z763⟩,⟨(R u91 Z1598 91),(R Z5780 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2616 u59 59),(R (R Z7686 u24 24) u88 88),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3353⟩,⟨⟨Z932,(R (R Z4807 u8 8) u72 72),Z932,Z932⟩,⟨(R u101 Z1940 101),(R (R Z6916 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2784,Z3661⟩⟩,⟨⟨⟨Z187,(R (R Z4002 u8 8) u72 72),Z187,Z187⟩,⟨(R (R Z1354 u74 74) u89 89),Z5058,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2329,(R (R Z7242 u10 10) u74 74),Z2329,Z2329⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z666,Z4348,Z666,Z666⟩,⟨Z1514,(R Z5467 u36 36),Z1514,Z1514⟩,⟨(R u44 Z2452 44),(R (R Z7431 u24 24) u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z803 u8 8),(R Z4716 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1654 u88 88),(R Z5849 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2649,Z7839,Z2649,Z2649⟩,Z3446⟩,⟨⟨Z992,(R (R (R Z4839 u8 8) u36 36) u72 72),Z992,Z992⟩,⟨(R (R Z2035 u8 8) u38 38),Z6953,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2811,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3813,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u21 Z1044 21),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z7015,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z2871⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R Z4046 u8 8) u72 72),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u27 Z1399 27),Z5125,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,(R (R Z7283 u10 10) u74 74),Z2371,Z2371⟩,Z3178⟩,⟨⟨Z705,Z4532,Z705,Z705⟩,⟨Z1542,Z5691,Z1542,Z1542⟩,⟨Z2488,(R (R Z7509 u24 24) u88 88),Z2488,Z2488⟩,Z3282⟩,⟨⟨(R u65 Z866 65),(R (R Z4757 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1814 u103 103),Z6773,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2695 u120 120),Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1114,Z1114⟩,⟨(R Z2222 u123 123),(R (R Z7186 u10 10) u74 74),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z2946⟩,⟨⟨(R u91 Z554 91),Z4158,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),Z5221,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,(R (R Z7334 u24 24) u88 88),Z2406,Z2406⟩,Z3200⟩,⟨⟨(R u7 Z729 7),Z4596,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u27 Z1570 27),(R Z5755 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,(R (R Z7664 u24 24) u88 88),Z2574,Z2574⟩,(R Z3314 u120 120)⟩,⟨⟨Z918,(R (R Z4792 u8 8) u72 72),Z918,Z918⟩,⟨(R u101 Z1892 101),Z6859,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2755,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3978 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u7 Z1168 7),Z5005,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u37 Z2285 37),(R (R Z7213 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z618,Z4250,Z618,Z618⟩,⟨Z1502,(R Z5381 u36 36),Z1502,Z1502⟩,⟨Z2438,Z7391,Z2438,Z2438⟩,Z3239⟩,⟨⟨(R Z775 u71 71),Z4672,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1627 u24 24),Z5789,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2623,Z7771,Z2623,Z2623⟩,Z3375⟩,⟨⟨Z936,(R (R Z4812 u8 8) u72 72),Z936,Z936⟩,⟨(R u37 Z1961 37),Z6926,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2797,Z3668⟩⟩,⟨⟨⟨Z191,(R (R (R Z4010 u8 8) u36 36) u72 72),Z191,Z191⟩,⟨(R (R Z1358 u74 74) u89 89),Z5066,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2342,(R (R Z7247 u10 10) u74 74),Z2342,Z2342⟩,(R u57 Z3118 57)⟩,⟨⟨Z671,(R Z4408 u120 120),Z671,Z671⟩,⟨Z1518,Z5479,Z1518,Z1518⟩,⟨Z2463,Z7440,Z2463,Z2463⟩,Z3266⟩,⟨⟨Z809,Z4726,Z809,Z809⟩,⟨(R Z1658 u88 88),(R Z5858 u120 120),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2656,Z7851,Z2656,Z2656⟩,Z3465⟩,⟨⟨(R Z1012 u24 24),(R (R Z4846 u8 8) u72 72),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R Z2058 u103 103) u120 120),(R (R Z6973 u24 24) u88 88),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,Z2829,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4870 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z2168 u74 74) u98 98),Z7029,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R Z2884 u24 24)⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4088,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u27 Z1403 27),Z5146,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,(R (R Z7289 u10 10) u74 74),Z2377,Z2377⟩,Z3184⟩,⟨⟨Z712,Z4542,Z712,Z712⟩,⟨Z1547,(R Z5714 u36 36),Z1547,Z1547⟩,⟨(R u121 Z2529 121),Z7541,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3291⟩,⟨⟨Z887,(R (R Z4761 u8 8) u72 72),Z887,Z887⟩,⟨Z1854,Z6782,Z1854,Z1854⟩,Z2700,Z3574⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3875,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1140,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1140,Z1140⟩,⟨(R u44 Z2229 44),(R (R Z7194 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z560,(R Z4176 u120 120),Z560,Z560⟩,⟨(R Z1470 u25 25),Z5282,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2415,(R (R Z7339 u24 24) u88 88),Z2415,Z2415⟩,Z3204⟩,⟨⟨(R u7 Z742 7),Z4612,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u91 Z1584 91),(R Z5768 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,(R (R Z7675 u24 24) u88 88),Z2585,Z2585⟩,Z3319⟩,⟨⟨Z924,(R (R Z4797 u8 8) u72 72),Z924,Z924⟩,⟨(R u101 Z1901 101),(R (R (R (R Z6905 u10 10) u24 24) u74 74) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2766,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3986 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5021,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u101 Z2310 101),(R (R (R (R Z7230 u10 10) u24 24) u74 74) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z2998⟩,⟨⟨(R Z640 u5 5),Z4304,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,⟨(R u44 Z2442 44),Z7406,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3246⟩,⟨⟨Z780,Z4688,Z780,Z780⟩,⟨(R Z1632 u24 24),Z5800,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2632,Z7804,Z2632,Z2632⟩,Z3382⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R (R Z6934 u24 24) u88 88),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R Z2801 u120 120),Z3691⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4020 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1379 91),(R Z5084 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),(R (R Z7261 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z679,Z4448,Z679,Z679⟩,⟨Z1528,(R Z5568 u120 120),Z1528,Z1528⟩,⟨Z2470,Z7474,Z2470,Z2470⟩,Z3270⟩,⟨⟨Z816,(R (R Z4739 u8 8) u72 72),Z816,Z816⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5872,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,Z2665,Z3509⟩,⟨⟨Z1018,(R (R Z4850 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z6978 u24 24) u88 88),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,(R (R Z2853 u103 103) u120 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1100 21),(R (R Z4883 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2207,(R (R Z7173 u10 10) u74 74),Z2207,Z2207⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4122,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1422 91),Z5180,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,Z7301,Z2381,Z2381⟩,Z3192⟩,⟨⟨(R Z719 u74 74),Z4550,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1551,Z5735,Z1551,Z1551⟩,⟨(R u34 Z2553 34),(R (R Z7654 u24 24) u88 88),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3297⟩,⟨⟨Z901,(R (R Z4766 u8 8) u72 72),Z901,Z901⟩,⟨(R Z1867 u98 98),(R (R Z6821 u24 24) u88 88),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u101 Z2729 101),Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4904,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 Z2236 44),(R (R (R (R Z7203 u10 10) u24 24) u74 74) u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u44 Z583 44),Z4184,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1489,Z5354,Z1489,Z1489⟩,⟨(R Z2429 u103 103),Z7349,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3208⟩,⟨⟨Z753,(R Z4636 u120 120),Z753,Z753⟩,⟨(R u91 Z1591 91),(R Z5773 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2592 u98 98),(R (R Z7680 u24 24) u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3339⟩,⟨⟨Z928,(R (R Z4802 u8 8) u72 72),Z928,Z928⟩,⟨(R u101 Z1933 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R Z2776 u38 38),Z3644⟩⟩,⟨⟨⟨Z175,(R (R Z3994 u8 8) u72 72),Z175,Z175⟩,⟨(R (R Z1331 u10 10) u25 25),Z5033,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7235 u10 10) u24 24) u74 74) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z650,Z4322,Z650,Z650⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨(R u44 Z2447 44),(R (R Z7426 u24 24) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3257⟩,⟨⟨Z787,Z4704,Z787,Z787⟩,⟨Z1645,Z5815,Z1645,Z1645⟩,⟨(R Z2644 u123 123),Z7814,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3403⟩,⟨⟨(R u91 Z979 91),(R (R Z4831 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2011,Z6942,Z2011,Z2011⟩,(R Z2805 u120 120),Z3729⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4030 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1388 91),Z5091,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,(R (R Z7268 u10 10) u74 74),Z2356,Z2356⟩,(R u121 Z3149 121)⟩,⟨⟨Z686,Z4468,Z686,Z686⟩,⟨Z1533,Z5601,Z1533,Z1533⟩,⟨Z2477,Z7481,Z2477,Z2477⟩,Z3274⟩,⟨⟨(R Z825 u72 72),(R (R Z4744 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1765,(R (R Z6750 u10 10) u74 74),Z1765,Z1765⟩,Z2681,Z3519⟩,⟨⟨Z1030,(R (R Z4856 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u121 Z2100 121),Z6988,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2858 u103 103),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3792,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1038 u88 88),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2117,Z7010,Z2117,Z2117⟩,Z2865⟩,⟨⟨(R Z297 u72 72),(R (R Z4040 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u27 Z1396 27),Z5101,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,(R (R Z7280 u10 10) u74 74),Z2367,Z2367⟩,Z3172⟩,⟨⟨Z699,(R Z4516 u36 36),Z699,Z699⟩,⟨Z1539,Z5656,Z1539,Z1539⟩,⟨Z2485,(R (R Z7504 u24 24) u88 88),Z2485,Z2485⟩,Z3279⟩,⟨⟨Z830,(R (R Z4753 u8 8) u72 72),Z830,Z830⟩,⟨Z1811,(R (R Z6759 u10 10) u74 74),Z1811,Z1811⟩,Z2689,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1105 21),(R (R Z4888 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7182 u10 10) u74 74),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z546 91),Z4142,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1427 91),(R Z5212 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2395,Z7309,Z2395,Z2395⟩,Z3197⟩,⟨⟨Z724,(R Z4584 u36 36),Z724,Z724⟩,⟨(R u27 Z1560 27),Z5750,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2563,(R (R Z7661 u24 24) u88 88),Z2563,Z2563⟩,Z3309⟩,⟨⟨Z913,(R (R Z4781 u8 8) u72 72),Z913,Z913⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6827 u24 24) u88 88),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R Z2748 u85 85),Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3891,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4959,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨Z2276,(R (R Z7210 u10 10) u74 74),Z2276,Z2276⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4226,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5377 u36 36),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2435,Z7384,Z2435,Z2435⟩,Z3220⟩,⟨⟨(R Z771 u71 71),Z4662,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1603,(R (R Z5783 u36 36) u120 120),Z1603,Z1603⟩,⟨(R Z2618 u59 59),Z7719,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3359⟩,⟨⟨Z933,(R (R (R Z4809 u8 8) u72 72) u120 120),Z933,Z933⟩,⟨(R u101 Z1941 101),Z6917,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2786,Z3663⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4004 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1355 u89 89),Z5062,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2335,(R (R Z7243 u10 10) u74 74),Z2335,Z2335⟩,Z3105⟩,⟨⟨Z668,(R Z4356 u120 120),Z668,Z668⟩,⟨Z1515,(R Z5470 u36 36),Z1515,Z1515⟩,⟨(R u44 Z2453 44),(R (R Z7432 u24 24) u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R Z3263 u123 123)⟩,⟨⟨Z804,(R Z4720 u120 120),Z804,Z804⟩,⟨Z1655,Z5850,Z1655,Z1655⟩,⟨Z2651,Z7840,Z2651,Z2651⟩,Z3449⟩,⟨⟨Z1003,(R (R Z4840 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R Z2036 u8 8) u36 36),Z6955,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2813,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1046 21),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7022,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2873⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R Z4048 u8 8) u72 72),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1400 27),Z5127,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R (R Z7285 u10 10) u74 74),Z2374,Z2374⟩,Z3180⟩,⟨⟨Z706,Z4536,Z706,Z706⟩,⟨Z1544,(R Z5708 u36 36),Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R (R Z7510 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3283⟩,⟨⟨(R u65 Z872 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1817 u103 103),Z6774,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2696 u120 120),Z3569⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1115,(R (R Z4895 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u44 Z2224 44),(R (R Z7187 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z555 91),Z4162,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1446,Z5234,Z1446,Z1446⟩,⟨Z2409,(R (R Z7335 u24 24) u88 88),Z2409,Z2409⟩,Z3201⟩,⟨⟨(R u7 Z732 7),(R Z4606 u120 120),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u27 Z1571 27),(R (R Z5757 u36 36) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2578,(R (R Z7665 u24 24) u88 88),Z2578,Z2578⟩,(R Z3315 u120 120)⟩,⟨⟨Z920,(R (R Z4793 u8 8) u72 72),Z920,Z920⟩,⟨(R u101 Z1893 101),(R (R Z6901 u10 10) u74 74),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2758,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3980 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z5008 u120 120),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R (R Z7214 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z619,Z4252,Z619,Z619⟩,⟨Z1503,Z5431,Z1503,Z1503⟩,⟨Z2439,Z7394,Z2439,Z2439⟩,Z3240⟩,⟨⟨(R Z776 u71 71),Z4676,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1628 u24 24),Z5793,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2626,Z7786,Z2626,Z2626⟩,Z3376⟩,⟨⟨(R u27 Z941 27),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6927,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2798,Z3670⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1364 27),Z5070,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2345,(R (R Z7257 u10 10) u74 74),Z2345,Z2345⟩,(R u121 Z3132 121)⟩,⟨⟨Z673,Z4422,Z673,Z673⟩,⟨Z1519,Z5492,Z1519,Z1519⟩,⟨Z2464,Z7462,Z2464,Z2464⟩,Z3267⟩,⟨⟨Z810,Z4730,Z810,Z810⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5869 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2658,Z3475⟩,⟨⟨Z1013,(R (R Z4847 u8 8) u72 72),Z1013,Z1013⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z6974 u24 24) u88 88),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,Z2830,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7030,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R Z2885 u24 24)⟩,⟨⟨(R u65 Z443 65),Z4096,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1404 27),Z5159,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R (R Z7290 u10 10) u74 74),Z2378,Z2378⟩,Z3186⟩,⟨⟨Z713,Z4544,Z713,Z713⟩,⟨Z1548,(R Z5716 u36 36),Z1548,Z1548⟩,⟨(R u121 Z2532 121),Z7560,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3293⟩,⟨⟨Z894,(R (R Z4762 u8 8) u72 72),Z894,Z894⟩,⟨Z1863,Z6787,Z1863,Z1863⟩,(R u37 Z2703 37),Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,(R (R Z4901 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u44 Z2230 44),(R (R Z7196 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z565,Z4178,Z565,Z565⟩,⟨Z1476,Z5292,Z1476,Z1476⟩,⟨Z2418,(R (R Z7340 u24 24) u88 88),Z2418,Z2418⟩,Z3205⟩,⟨⟨(R u7 Z744 7),Z4614,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u91 Z1585 91),(R (R Z5770 u36 36) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u98 98),(R (R Z7676 u24 24) u88 88),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3321⟩,⟨⟨Z925,(R (R Z4798 u8 8) u72 72),Z925,Z925⟩,⟨(R u101 Z1902 101),(R (R Z6906 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2768,Z3639⟩⟩,⟨⟨⟨Z141,(R (R Z3988 u8 8) u72 72),Z141,Z141⟩,⟨Z1318,Z5022,Z1318,Z1318⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7232 u10 10) u24 24) u74 74) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z642 u5 5),Z4308,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1507,Z5452,Z1507,Z1507⟩,⟨Z2443,Z7407,Z2443,Z2443⟩,Z3247⟩,⟨⟨Z781,Z4692,Z781,Z781⟩,⟨Z1635,(R Z5803 u120 120),Z1635,Z1635⟩,⟨Z2639,Z7807,Z2639,Z2639⟩,Z3384⟩,⟨⟨(R u91 Z971 91),(R (R Z4826 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),Z6935,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2802 u120 120),Z3694⟩⟩,⟨⟨⟨Z247,(R (R Z4022 u8 8) u72 72),Z247,Z247⟩,⟨(R u91 Z1380 91),Z5085,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),(R (R Z7264 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z680,(R Z4456 u120 120),Z680,Z680⟩,⟨Z1529,Z5587,Z1529,Z1529⟩,⟨Z2471,Z7475,Z2471,Z2471⟩,Z3271⟩,⟨⟨Z819,(R (R Z4740 u8 8) u72 72),Z819,Z819⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z6714 u10 10) u74 74),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,Z2675,Z3510⟩,⟨⟨Z1019,(R (R Z4851 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u57 Z2067 57),(R (R Z6979 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z2855 u103 103) u120 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1101 21),(R (R Z4884 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2209,(R (R Z7174 u10 10) u74 74),Z2209,Z2209⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z518 27),Z4124,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),(R Z5187 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,Z7302,Z2382,Z2382⟩,Z3193⟩,⟨⟨(R Z720 u74 74),(R Z4556 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1552,Z5736,Z1552,Z1552⟩,⟨Z2554,(R (R Z7655 u24 24) u88 88),Z2554,Z2554⟩,Z3300⟩,⟨⟨Z906,(R (R Z4767 u8 8) u72 72),Z906,Z906⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6823 u24 24) u88 88),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u101 Z2732 101),Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4910,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2239 44),(R (R Z7204 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z596,Z4196,Z596,Z596⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5363 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2430 u103 103),Z7371,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3209⟩,⟨⟨Z754,Z4648,Z754,Z754⟩,⟨(R u91 Z1592 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2593 u98 98),(R (R Z7682 u24 24) u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3341⟩,⟨⟨Z929,(R (R (R Z4803 u8 8) u36 36) u72 72),Z929,Z929⟩,⟨(R u101 Z1934 101),(R (R Z6912 u10 10) u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R Z2777 u38 38),Z3645⟩⟩,⟨⟨⟨Z176,(R (R Z3996 u8 8) u72 72),Z176,Z176⟩,⟨Z1344,Z5036,Z1344,Z1344⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7236 u10 10) u24 24) u74 74) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3100 u123 123)⟩,⟨⟨Z651,Z4324,Z651,Z651⟩,⟨Z1511,(R Z5464 u36 36),Z1511,Z1511⟩,⟨(R u44 Z2448 44),(R (R Z7428 u24 24) u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3258 u123 123)⟩,⟨⟨Z789,Z4708,Z789,Z789⟩,⟨Z1648,Z5820,Z1648,Z1648⟩,⟨(R Z2646 u123 123),Z7833,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3441⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6947 u24 24) u88 88),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2806,Z3742⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4032 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1390 91),Z5093,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2358,(R (R Z7270 u10 10) u74 74),Z2358,Z2358⟩,(R u121 Z3150 121)⟩,⟨⟨Z687,Z4470,Z687,Z687⟩,⟨Z1535,Z5606,Z1535,Z1535⟩,⟨Z2481,Z7482,Z2481,Z2481⟩,Z3275⟩,⟨⟨Z826,(R (R Z4746 u8 8) u72 72),Z826,Z826⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R (R (R Z6752 u10 10) u24 24) u74 74) u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2682,Z3521⟩,⟨⟨Z1031,(R (R Z4857 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u121 Z2102 121),Z7001,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2860,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25043 ok25043)
