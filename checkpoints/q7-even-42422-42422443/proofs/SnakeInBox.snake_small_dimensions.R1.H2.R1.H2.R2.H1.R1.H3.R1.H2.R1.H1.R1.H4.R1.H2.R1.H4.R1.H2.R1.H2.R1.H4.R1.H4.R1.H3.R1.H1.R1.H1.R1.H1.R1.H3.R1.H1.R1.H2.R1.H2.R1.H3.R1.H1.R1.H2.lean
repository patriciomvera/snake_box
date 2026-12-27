import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s29235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 15302230116) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925339) (lf 12617932860) (lf 1925339) (lf 1925339)) (node (lf 15906726117) (lf 127553684439066) (lf 15906726117) (lf 15906726117))) (node (node (lf 17985404941) (lf 3187075) (lf 17985404941) (lf 17985404941)) (node (lf 11879702701) (lf 9150593950447406153752) (lf 11879702701) (lf 11879702701)) (node (lf 6376104027) (lf 990900775847247923) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 140753327095916) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477275) (lf 878300893987373086) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 1135012670757371968) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 6493974566855176880140) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664395965) (lf 1071944679627030560) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625612834976808796184) (lf 138551888470140) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 1035953272043389028) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229092) (lf 130851414065166) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293453) (lf 990900775847329862) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3293521) (lf 1204363) (lf 1204363)) (node (lf 163831125229602) (lf 123157382692916) (lf 163831125229602) (lf 163831125229602)) (node (lf 2752593) (lf 15838666860) (lf 2752593) (lf 2752593)) (node (lf 69826438291503) (lf 108862657576996) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7600842271574514024582) (lf 13087506460) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466515) (lf 9297996768450533867548) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 130849870561360) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 8560081968405024210970) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730843) (lf 95669055479854) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004372998078618) (lf 1135043457082949752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 8781388846397831544844) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106334) (lf 8117360116132747804708) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 864779649745649816) (lf 1144050654123114616) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241696) (lf 9395658764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143297191) (lf 6493992582353198022670) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391773) (lf 1062970465587003472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025444) (lf 15436677222) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 696403) (lf 806234503990509600) (lf 696403) (lf 696403)) (node (lf 17248936169) (lf 108864268189756) (lf 17248936169) (lf 17248936169))) (node (node (lf 10671546515) (lf 14228217940) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 8264898036627138740254) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 6493893502061884063756) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1121531563521933496) (lf 8707854079378573721626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52229017165839) (lf 878307492533633076) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665309) (lf 7896071253637961613364) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490593) (lf 8781541968785162420236) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680482238421467232) (lf 8191345250811324891172) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 10773348927598900822020) (lf 123155772080156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602263833815416992) (lf 1112510063635562508) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638257833) (lf 7305757407988951777294) (lf 15638257833) (lf 15638257833)) (node (lf 3260715) (lf 8707908158857985982556) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11342651525) (lf 3162479) (lf 11342651525) (lf 11342651525)) (node (lf 131404458762415) (lf 138553498501216) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553853078) (lf 990890335318802468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007251) (lf 14898937936) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426501156891) (lf 878307490654584856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639465) (lf 1035937876733116456) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 120955675049996) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 8117360113933724549152) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 1026927930309902400) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 8265096213702441074752) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315693667) (lf 8707908114877520871436) (lf 7315693667) (lf 7315693667)) (node (lf 17249018081) (lf 1062946276331094064) (lf 17249018081) (lf 17249018081))) (node (node (lf 8412526040113757855876) (lf 11544100904) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 806234502782550030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255299691) (lf 8707854072781503954958) (lf 8255299691) (lf 8255299691)) (lf 3473719)))) (node (node (node (node (lf 286727) (lf 3227975) (lf 286727) (lf 286727)) (node (lf 11342766245) (lf 98967723868206) (lf 11342766245) (lf 11342766245)) (node (lf 15906611405) (lf 974928) (lf 15906611405) (lf 15906611405)) (node (lf 16980484325) (lf 90170691190816) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766697) (lf 9150341751067296202780) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087635) (lf 1112511167039520838) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 6936714446720102334490) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569883) (lf 954870333990141982) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 125357748748388) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 8560009903114404757516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345000124) (lf 8707854082677108604960) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10625756967207516225560) (lf 1144031966183538774) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 8412679184486756958292) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 693632413309550606) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244303) (lf 1071965570347958342) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 1342130966965370914) (lf 123157785346106) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1728595) (lf 16577839214) (lf 1728595) (lf 1728595)) (node (lf 1648386740300070958) (lf 127554355527716) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10403111059) (lf 1409163) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950966136882) (lf 9371810766343270563868) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332555816989) (lf 999920075568562268) (lf 53332555816989) (lf 53332555816989)) (node (lf 974951) (lf 8781496940485470027802) (lf 974951) (lf 974951))) (node (node (lf 121508719730829) (lf 13423181963) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 7084387489496965791790) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 8191147079233580695564) (lf 6510321745) (lf 6510321745)) (node (lf 9408965512754617893054) (lf 7305757420083579682852) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 86871619387416) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 806232303625043980) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 8117306060842591354894) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211553) (lf 1062971565098647632) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171591) (lf 3359079) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 117661971955796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16376307922) (lf 1112497970349654048) (lf 16376307922) (lf 16376307922)) (node (lf 15906709681) (lf 127555966140476) (lf 15906709681) (lf 15906709681))) (node (node (lf 7895918115861830975622) (lf 15033524320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 1144008873956327454) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 8190993956846249820172) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833435) (lf 9445777885523826507802) (lf 8523833435) (lf 8523833435))) (node (node (lf 88521357615255) (lf 1135014320561684532) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138605) (lf 9298276004821570879540) (lf 106115557138605) (lf 106115557138605)) (node (lf 1153045214564941984) (lf 1044912086343876620) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249067261) (lf 8781650068370359042084) (lf 17249067261) (lf 17249067261))) (node (node (lf 125906229436579) (lf 139648446742556) (lf 125906229436579) (lf 125906229436579)) (node (lf 21744091220) (lf 1044933529236733964) (lf 21744091220) (lf 21744091220)) (node (lf 15638241449) (lf 8191246159524894654478) (lf 15638241449) (lf 15638241449)) (node (lf 3211569) (lf 8707908159957497610334) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92369178378372) (lf 3342703) (lf 92369178378372) (lf 92369178378372)) (node (lf 855780697969049742) (lf 138555109113976) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167513) (lf 1153019921904435236) (lf 5839167513) (lf 5839167513)) (node (lf 2023635) (lf 17180917840) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 878288799225069596) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 954858790057574446) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 130851279847436) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 8781442900588476366880) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191210140627843104910) (lf 1135012668542779456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592315) (lf 9298122889031309770816) (lf 4362592315) (lf 4362592315)) (node (lf 7852597349) (lf 9445804899425009385484) (lf 7852597349) (lf 7852597349)) (node (lf 9482770506747171569856) (lf 8707854091473201627184) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 6912598055) (lf 123156577386536) (lf 6912598055) (lf 6912598055)) (node (lf 22146793562) (lf 990890333842407438) (lf 22146793562) (lf 22146793562)) (node (lf 15906726115) (lf 9445732842930482954254) (lf 15906726115) (lf 15906726115)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 116559910174766) (lf 11879653541) (lf 11879653541)) (node (lf 16040714439) (lf 14764925020) (lf 16040714439) (lf 16040714439)) (node (lf 16980484269) (lf 10738073632) (lf 16980484269) (lf 16980484269))) (node (node (lf 148436083138566) (lf 3383707) (lf 148436083138566) (lf 148436083138566)) (node (lf 864788446912544936) (lf 954857689472204828) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255135771) (lf 120958292295760) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 8191093043734633545754) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569869) (lf 1144001176099864606) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 139651399909502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918370892693662) (lf 6493992581253686394892) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 8707863089876363362336) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954589) (lf 1135030260728823904) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356260913) (lf 9371954912317672259668) (lf 35738356260913) (lf 35738356260913)) (node (lf 108203214782563847118798886) (lf 6051252710184853962766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391763) (lf 8707854103567829532742) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 13423345728) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 891811142845382682) (lf 14430150867) (lf 14430150867)) (node (lf 16040911055) (lf 108863462883376) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 12080734260) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 1035937875927810076) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057749) (lf 1062971569863491678) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023655) (lf 8781541976481743814682) (lf 2023655) (lf 2023655))) (node (node (lf 8117414157133615939724) (lf 138550008963196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977629) (lf 8265006131814288850990) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555735073) (lf 7305757406889440149516) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841345) (lf 8117459195324550135844) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11208532131) (lf 11544002588) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728417) (lf 806241099718197260) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500754985) (lf 8781388847497343172622) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 1071984262045827152) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3539303) (lf 10134610055) (lf 10134610055)) (node (lf 3288719375) (lf 138552693194836) (lf 3288719375) (lf 3288719375)) (node (lf 6376054855) (lf 999887086193197088) (lf 6376054855) (lf 6376054855)) (node (lf 130857723297968) (lf 13288210502) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12416458905) (lf 16644137080) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 9150449838557864919070) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 9445372553860781031436) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 738678305187987488) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357582479) (lf 1135014320964337722) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472877) (lf 9150449853951027707962) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023779) (lf 8191345237617185357836) (lf 15504023779) (lf 15504023779)) (node (lf 17249067233) (lf 891809488611885104) (lf 17249067233) (lf 17249067233))) (node (node (lf 125906229469349) (lf 13423067166) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1112518859728715788) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 9445624756539425865742) (lf 16712016041) (lf 16712016041)) (lf 3375413))) (node (node (node (lf 109962438312070) (lf 3473779) (lf 109962438312070) (lf 109962438312070)) (node (lf 1071961176664227982) (lf 7084387477402337886232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967253) (lf 135801497845808) (lf 8120967253) (lf 8120967253)) (node (lf 2056371) (lf 130856648556636) (lf 2056371) (lf 2056371))) (node (node (lf 120407194820755) (lf 878307490923020316) (lf 120407194820755) (lf 120407194820755)) (node (lf 94300641436780481642561560) (lf 109963243782196) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12913288357932669026390) (lf 6493947545257412608012) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 139105067180253) (lf 8781496943784004911136) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 35736342749213) (lf 116561655914580) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341791) (lf 9298276011418640646208) (lf 4228341791) (lf 4228341791)) (node (lf 7852564517) (lf 96766553096206) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 8781695110963702595632) (lf 3252619) (lf 3252619))) (node (node (lf 15503515811) (lf 138549740404776) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 12013748250) (lf 1925325) (lf 1925325)) (node (lf 1126030764565946594) (lf 8781713106670514438158) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 138550143057966) (lf 12416589993) (lf 12416589993)) (node (lf 16040714383) (lf 15570231400) (lf 16040714383) (lf 16040714383)) (node (lf 139104127393965) (lf 130852622024736) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 3309953) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 417811) (lf 9150395794262824747036) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 127555362160720) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 7305703371390492999706) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638235) (lf 109964250382376) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 1117015864433901664) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 8117306059743079727116) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887647) (lf 8781713116566119088160) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677893785) (lf 1117019164512288870) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567473) (lf 9298276029010826690656) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777095) (lf 8191075022739054264334) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244315) (lf 9445732873716808532038) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1351813) (lf 3211615) (lf 1351813) (lf 1351813)) (node (lf 130304812884133) (lf 138551351017536) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 999897533902471194) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 127555160834096) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893331) (lf 12886040640) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319140) (lf 9150611967044938924060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861204) (lf 1153057310131617900) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 113643749955258445950943288) (lf 1062934181703188506) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18144022454287) (lf 878307492130979886) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658630518499585720348) (lf 9150539919346505515054) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8657838113) (lf 8117459182130410602508) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590881) (lf 1044925280483409956) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 891789700019830796) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843598295080) (lf 8117360104038119899150) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3522857) (lf 8560289170271767347292) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 139652339056726) (lf 7449468943) (lf 7449468943)) (node (lf 122609976533143) (lf 891802890870874148) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 129755660517446) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 17046790270) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023575) (lf 1008900885806055464) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344028) (lf 96766418878476) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816699) (lf 8781388857392947822624) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365609119) (lf 954870336271843392) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971869) (lf 9298167921729048674362) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772442787) (lf 9445723834631716569100) (lf 15772442787) (lf 15772442787)) (node (lf 141304224751809) (lf 8781541988576371720240) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8412526040113757855906) (lf 125354929586206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 1153019920293822476) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1071934784022380558) (lf 1925227) (lf 1925227)) (lf 3522869))) (node (node (node (lf 1269899) (lf 3408249) (lf 1269899) (lf 1269899)) (node (lf 167129056133160) (lf 8412670144302153367576) (lf 167129056133160) (lf 167129056133160)) (node (lf 1549291054145634328) (lf 990895284127760444) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9224480056518695862450) (lf 130856782774366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 963877533110681628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 1135009372222488634) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 8559982881516640485388) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653501) (lf 8781541979780278698016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293663) (lf 126457260564582) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 1135023667752697940) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132901) (lf 120955809267726) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178765) (lf 8560280145480326545468) (lf 3178765) (lf 3178765))) (node (node (lf 8486285992611741450374) (lf 12886310976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 12013830180) (lf 1925327) (lf 1925327)) (node (lf 200118431989860) (lf 103364428267546) (lf 200118431989860) (lf 200118431989860)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582308) (lf 16644407416) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794187) (lf 13289021510) (lf 1794187) (lf 1794187)) (node (lf 16980484331) (lf 129752707727386) (lf 16980484331) (lf 16980484331))) (node (node (lf 147336437276676) (lf 3219847) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751783081) (lf 900812294920142876) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869907) (lf 990900781685899334) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 6936696432321592819738) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521691) (lf 864777999202385950) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 1144019870012129344) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 720652911562194956) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104127525053) (lf 1153009474127659040) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625756950164884652056) (lf 963886881576763476) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 1117018065336205412) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 140747018862606) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326221) (lf 999907975236288582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 163834346455074) (lf 138550545711156) (lf 163834346455074) (lf 163834346455074)) (node (lf 22549364817) (lf 16577822828) (lf 22549364817) (lf 22549364817)) (node (lf 1648386740300103782) (lf 11006509092) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1204243) (lf 10604339230) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 900825489059872796) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 135805658841168) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 8707655920994969059354) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914654638221) (lf 107214464712756) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 1144050656337707128) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 7305703363693911605260) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099734106302) (lf 8191147092427720228900) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008911880453079196) (lf 1144050657881211000) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421857) (lf 12013633548) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394310) (lf 6936714440123032567822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490077) (lf 1071977664975962192) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 1062946280693858444) (lf 16644636792) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 761941) (lf 738678307805233184) (lf 761941) (lf 761941)) (node (lf 16040927409) (lf 12617121852) (lf 16040927409) (lf 16040927409))) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 837764099294576670) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 7305550241306580729868) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315186360) (lf 9445723842328297963546) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 34636696870927) (lf 109964250480692) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 8265006135112823734324) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474209) (lf 9445624755439914237964) (lf 141302345474209) (lf 141302345474209)) (node (lf 14167680482238421270592) (lf 8707854084876131860516) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 95119098552483) (lf 125354795368476) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630403) (lf 999897532962947084) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 8560136005003482988558) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309867) (lf 8781695135152958406748) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13490135173) (lf 3211631) (lf 13490135173) (lf 13490135173)) (node (lf 131403519221903) (lf 139653010145376) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 999889283538378788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 15570108496) (lf 2007219) (lf 2007219))) (node (node (lf 10404369013426366930962) (lf 109964250251288) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825639449) (lf 1117002670025932840) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034719) (lf 122055186694156) (lf 53332690034719) (lf 53332690034719)) (node (lf 68727732019261) (lf 8191147090228696973344) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7010483411371519295630) (lf 1035935129564659776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401632412) (lf 8412670166292385923136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778806309) (lf 8781695091172493295628) (lf 6778806309) (lf 6778806309)) (node (lf 17249018049) (lf 1071953475720052784) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 846775145766289422) (lf 15638012103) (lf 15638012103)) (node (lf 909419) (lf 8781641049076476379150) (lf 909419) (lf 909419)) (lf 3522871)))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 102266258800686) (lf 11879653543) (lf 11879653543)) (node (lf 14832738445) (lf 2023504) (lf 14832738445) (lf 14832738445)) (node (lf 15906676941) (lf 96767761055776) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828892453707914) (lf 3441021) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879686313) (lf 783720903631814684) (lf 11879686313) (lf 11879686313)) (node (lf 8255168603) (lf 1112516664597741638) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 7305649328194964455450) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 1008893187278503966) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124059) (lf 126457260376166) (lf 4094124059) (lf 4094124059)) (node (lf 8265145767599913156766) (lf 8707583855704349605900) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513899808129212) (lf 8781641058972081029152) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10625756967207516209176) (lf 1026943873429831776) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 9150548947436481200212) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8191048001141289992206) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 1153030364848586822) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3178845) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 125356808634426) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 17181335680) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 129753378816036) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 1597612) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530148) (lf 954873082634993692) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718605909) (lf 1112511168515915868) (lf 68725718605909) (lf 68725718605909)) (node (lf 974935) (lf 891797393983979546) (lf 974935) (lf 974935))) (node (node (lf 846764701413228684) (lf 116561320181844) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064504349) (lf 9297996778346138517550) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838173) (lf 8560081960708442816524) (lf 8657838173) (lf 8657838173)) (node (lf 2105473) (lf 8117414159328276348964) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 125354526933016) (lf 303139) (lf 303139)) (node (lf 106115557171361) (lf 738667308125552652) (lf 106115557171361) (lf 106115557171361)) (node (lf 1908841) (lf 8191093037137563779086) (lf 1908841) (lf 1908841)) (node (lf 3277089) (lf 1071978764487606352) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 990879885126164512) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248919729) (lf 129754989428796) (lf 17248919729) (lf 17248919729))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 7084387480700872769566) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 8559928838321111941132) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 6493992592248802672672) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615247) (lf 1144021519816441908) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138589) (lf 7822284280641524072506) (lf 106115557138589) (lf 106115557138589)) (node (lf 140752589668512) (lf 1062926485121794060) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304359002305) (lf 9445732855025110859812) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517413531813) (lf 92369580261406) (lf 99517413531813) (lf 99517413531813)) (node (lf 21743960068) (lf 1044912087350706188) (lf 21743960068) (lf 21743960068)) (node (lf 136904835899593) (lf 8560181040999756775438) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244337) (lf 8781695136252470034526) (lf 3244337) (lf 3244337)))) (node (node (node (lf 109961364422788) (lf 3482023) (lf 109961364422788) (lf 109961364422788)) (node (lf 1071961176731410598) (lf 139654620758136) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967255) (lf 846775148047990832) (lf 8120967255) (lf 8120967255)) (node (lf 2023603) (lf 122060555403356) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 94568470110236) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 1026916384095633454) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451415) (lf 140746884644876) (lf 69825364451415) (lf 69825364451415)) (node (lf 68726792364093) (lf 7305757417884556427296) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140627843072142) (lf 1135014321366990912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592303) (lf 9150593972437638709312) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 84671925010446) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 8781641067768174051376) (lf 3162371) (lf 3162371))) (node (node (lf 11745435815) (lf 125355600674856) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 1062947927880466446) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 8707908115977032499214) (lf 16846266603) (lf 16846266603)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 117659421818926) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165199) (lf 14899634270) (lf 13893165199) (lf 13893165199)) (node (lf 15906480301) (lf 120957017227296) (lf 15906480301) (lf 15906480301))) (node (node (lf 148437156880390) (lf 3408255) (lf 148437156880390) (lf 148437156880390)) (node (lf 434227) (lf 1135001674567352348) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 135804450734160) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 8707601877799440515098) (lf 16712114389) (lf 16712114389))) (node (node (lf 10478164998020239958042) (lf 1144021518340046878) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 105016045559963) (lf 1008923975818674262) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371950412022486253726) (lf 6936714439023520940044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 8781650066171335786528) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862583857) (lf 9298185950421209350228) (lf 70922862583857) (lf 70922862583857)) (node (lf 108203214755541699262988326) (lf 6936696425724523053070) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227927) (lf 8781641079862801956934) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106501) (lf 3293533) (lf 106501) (lf 106501)) (node (lf 130304812916909) (lf 123158187999296) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698586323) (lf 98416626106394) (lf 14698586323) (lf 14698586323)) (node (lf 16040911023) (lf 11811815472) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080579607) (lf 13087703092) (lf 2080579607) (lf 2080579607)) (node (lf 846777897163571364) (lf 1117002669220626460) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555767837) (lf 1112518865231642718) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023639) (lf 990876586591518746) (lf 2023639) (lf 2023639))) (node (node (lf 990895282651873420) (lf 139649520590974) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 9298023799943902789678) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313249) (lf 8117414146134136815628) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808609) (lf 8191246171619522560036) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15235063971) (lf 95667980976156) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 846775145632071692) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 9445471634152094990350) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375401) (lf 1071986461069115472) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (node (lf 5839052823) (lf 1062947929088426016) (lf 5839052823) (lf 5839052823)) (node (lf 140753462198448) (lf 120959567364166) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 101165808427158) (lf 16644595832) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023615) (lf 1117002669354844190) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 84671790792716) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 8117306070738196004896) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326807) (lf 1144021520219095098) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472861) (lf 8412670162993851039802) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789603) (lf 8560280119092047478796) (lf 15369789603) (lf 15369789603)) (node (lf 17249067201) (lf 8117459201921619902512) (lf 17249067201) (lf 17249067201))) (node (node (lf 99517413499013) (lf 116558836432926) (lf 99517413499013) (lf 99517413499013)) (node (lf 179227241136199) (lf 1071933684510515212) (lf 179227241136199) (lf 179227241136199)) (node (lf 15638012073) (lf 999877188910710798) (lf 15638012073) (lf 15638012073)) (lf 3391797))) (node (node (node (lf 109962438312068) (lf 3539315) (lf 109962438312068) (lf 109962438312068)) (node (lf 1450033) (lf 9298023787849274884120) (lf 1450033) (lf 1450033)) (node (lf 6510256153) (lf 990890336124108848) (lf 6510256153) (lf 6510256153)) (node (lf 1859795) (lf 140752253354076) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 109961632899100) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 1135006073687605300) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393756520478) (lf 693631313797922828) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 139105067180221) (lf 891800692518862880) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53328528793629) (lf 117661167542358) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 1008922878186094676) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 103363622961166) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3318163) (lf 8117459208518689669180) (lf 3318163) (lf 3318163))) (node (node (lf 11745419399) (lf 11678351406) (lf 11745419399) (lf 11745419399)) (node (lf 1679499) (lf 10335739930) (lf 1679499) (lf 1679499)) (node (lf 1941613) (lf 87971265249306) (lf 1941613) (lf 1941613)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 139649654702126) (lf 15637815465) (lf 15637815465)) (node (lf 1071978770998018190) (lf 16577790056) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298226494919463764140) (lf 140748226822176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394254614662) (lf 10201686040) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482931) (lf 9297969746852769595420) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 135805256138832) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 792718202181648410) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682651) (lf 1008913530189774888) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261234) (lf 1135030262943416416) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 8191093036038052151308) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 9445795903220870905888) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863938201) (lf 1135033563021803622) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862567457) (lf 9372063005305799114848) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777063) (lf 8560009904213916385294) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277083) (lf 8781695123058330501190) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3244383) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1112511164086730778) (lf 14698569875) (lf 14698569875)) (node (lf 16040960233) (lf 129754184122416) (lf 16040960233) (lf 16040960233))) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319574692) (lf 9150620974244193681436) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839366271999406669852) (lf 78074720927756) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315284712) (lf 1071941381092147226) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165851) (lf 109964250431534) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 8264979113515059462196) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010214945) (lf 8191246158425383026700) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590849) (lf 1062939679261327396) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528088969251) (lf 13423050780) (lf 55528088969251) (lf 55528088969251)) (node (lf 9445602264933595545760) (lf 1112497969007476748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257893) (lf 8191147080333092323342) (lf 15638257893) (lf 15638257893)) (node (lf 3162411) (lf 8707863122861712195676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342651527) (lf 3260781) (lf 11342651527) (lf 11342651527)) (node (lf 97318524477583) (lf 125359358771296) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951430) (lf 891811143516471332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 130855172161606) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 17047249022) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 7822257249148155150376) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811278492) (lf 103363488743436) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16846250171) (lf 9445471644047699640352) (lf 16846250171) (lf 16846250171))) (node (node (lf 87421577519247) (lf 963877535526600768) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 9298276008120105762874) (lf 139100905906333) (lf 139100905906333)) (node (lf 8634112179769926238370) (lf 8560289126291302236172) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050849) (lf 990888681219424304) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412490009117514285188) (lf 136350046027806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 12013649934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 1152999578523009038) (lf 7449976939) (lf 7449976939)) (lf 3359031))) (node (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 167130062790702) (lf 9150539907251877609496) (lf 167130062790702) (lf 167130062790702)) (node (lf 1549304248956272664) (lf 999902483382517820) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2007157) (lf 129757942218856) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 1008892087766876188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 109964049088576) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 8707556834106585333772) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224522429) (lf 9445624766435030515744) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 35736342732825) (lf 136352864755832) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 1026938376207237206) (lf 12953575611) (lf 12953575611)) (node (lf 134705812644005) (lf 122055320911886) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 8707863105269526151228) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 1638572) (lf 1384489) (lf 1384489)) (node (lf 1695883) (lf 16577232932) (lf 1695883) (lf 1695883)) (node (lf 200119438647402) (lf 10335420442) (lf 200119438647402) (lf 200119438647402)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 10920940896786378440740) (lf 16912842876) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925259) (lf 655411) (lf 1925259) (lf 1925259)) (node (lf 15906726061) (lf 130852219371546) (lf 15906726061) (lf 15906726061))) (node (node (lf 774704907278172292) (lf 3375485) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702697) (lf 8412471988117571960860) (lf 11879702697) (lf 11879702697)) (node (lf 8255152219) (lf 990900777659367494) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 720660608143589402) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025421) (lf 878307491057238046) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 116561655726164) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 8117288045344570212364) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131228) (lf 8191345248612301635616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87046201075363972919820312) (lf 1135023667417153620) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819325087) (lf 1117019164847833190) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 6051225688587089690638) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162383) (lf 1044943972181082182) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 163834346553390) (lf 105565599039546) (lf 163834346553390) (lf 163834346553390)) (node (lf 22549364817) (lf 15972810803) (lf 22549364817) (lf 22549364817)) (node (lf 1648378493627318318) (lf 120957285662756) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1812127763) (lf 13087522846) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 9150449837458353291292) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 140749501890640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 8781442897289941483546) (lf 991351) (lf 991351))) (node (node (lf 121506840682637) (lf 102266125246522) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 1144052855360962684) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 792710505600253964) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099733975230) (lf 8707655926492527198244) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008911880453079192) (lf 1144052853146370172) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691323553) (lf 9396215820) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 7305649321597894688782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490079) (lf 1153042459476590672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3391845) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877965025420) (lf 16913072252) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134155184283858) (lf 846775146974248992) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248936113) (lf 120958896275516) (lf 17248936113) (lf 17248936113))) (node (node (lf 10671546503) (lf 14362435670) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 963864888861179934) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 639588118269378572) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849851) (lf 8560289133987883630618) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915343) (lf 954870335466537012) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 8412670159695316156468) (lf 103916399599773) (lf 103916399599773)) (node (lf 140752589668572) (lf 990868890010124300) (lf 140752589668572) (lf 140752589668572)) (node (lf 14167680482238152835136) (lf 8781641061171104284708) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 99517145063587) (lf 136349911810076) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 1112511163147206668) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 891790796914212878) (lf 16712016101) (lf 16712016101)) (node (lf 3326251) (lf 9445777921807710224476) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490266245) (lf 3285391) (lf 13490266245) (lf 13490266245)) (node (lf 131403384938639) (lf 126459138850916) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272597) (lf 999889285216452644) (lf 6510272597) (lf 6510272597)) (node (lf 2056439) (lf 15838576720) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501148690) (lf 954870333587488792) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639541) (lf 9150539916047970631720) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 127552744914956) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 8560081971703559094304) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191075032088930599054) (lf 1116998270033264704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298010295745849426076) (lf 9150539929242110165056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315726437) (lf 9445777877827245113356) (lf 7315726437) (lf 7315726437)) (node (lf 141303956119745) (lf 8191345257408394657840) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 3154452519) (lf 105564391079976) (lf 3154452519) (lf 3154452519)) (node (lf 15570903238) (lf 891811142040076302) (lf 15570903238) (lf 15570903238)) (node (lf 1007723) (lf 8560289127390813863950) (lf 1007723) (lf 1007723)) (lf 3326265)))) (node (node (node (node (lf 1161947396767268868) (lf 3342663) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 15637749927) (lf 105564793733166) (lf 15637749927) (lf 15637749927)) (node (lf 15906480269) (lf 14764703795) (lf 15906480269) (lf 15906480269)) (node (lf 15906676909) (lf 103364830920736) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 810742501396086812) (lf 12953460909) (lf 12953460909)) (node (lf 6376087579) (lf 1062958375723958342) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 738675006653104154) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 1116979578335592478) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341787) (lf 136352865026168) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161194654) (lf 8781370831999322030092) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9335178535360133824700) (lf 9445723845626832846880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357631641) (lf 1117015862219309152) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 8412724220483030745172) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 8559982882616152113166) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293455) (lf 8191345269503022563398) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3195229) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 136351925076026) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 806234503587856410) (lf 6107603027) (lf 6107603027)) (node (lf 16040943791) (lf 130852890460196) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 11678081070) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 963880281889751068) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133398294557) (lf 1112518865097424988) (lf 51133398294557) (lf 51133398294557)) (node (lf 2040055) (lf 8117459189826991996954) (lf 2040055) (lf 2040055))) (node (node (lf 990879889489084556) (lf 123158389948512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860085) (lf 7822284274044454305838) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 8707655913298387664908) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841401) (lf 8781496945983028166692) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 319523) (lf 86871887822876) (lf 319523) (lf 319523)) (node (lf 106115557105825) (lf 806234502648332300) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755045) (lf 8560027918612425900046) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326241) (lf 1153043558988234832) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (node (lf 16376365269) (lf 990879886938439712) (lf 16376365269) (lf 16376365269)) (node (lf 17248886961) (lf 130854501072956) (lf 17248886961) (lf 17248886961))) (node (node (lf 2214797335) (lf 15302418532) (lf 2214797335) (lf 2214797335)) (node (lf 1466519) (lf 8412553054010376405022) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 8707502790911056789516) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114833147) (lf 6936714450018637217824) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282395) (lf 878307492936286266) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 7896071256936496496698) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589652128) (lf 1071933684510752780) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249067257) (lf 8781713118765142343716) (lf 17249067257) (lf 17249067257))) (node (node (lf 95119098552453) (lf 95668115193886) (lf 95119098552453) (lf 95119098552453)) (node (lf 21744091140) (lf 1062926485121556492) (lf 21744091140) (lf 21744091140)) (node (lf 136904835899561) (lf 8707754993589701623822) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309873) (lf 8781713150650979549278) (lf 3309873) (lf 3309873)))) (node (node (node (lf 109962438164612) (lf 3359091) (lf 109962438164612) (lf 109962438164612)) (node (lf 1071953480082833550) (lf 139654889193596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510272537) (lf 1112497971423395888) (lf 6510272537) (lf 6510272537)) (node (lf 2056419) (lf 127558113624156) (lf 2056419) (lf 2056419))) (node (node (lf 102814874558611) (lf 107213927710748) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639529) (lf 837768498280611892) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451359) (lf 5903651734897633214476) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852675792889672658419772) (lf 8117414157129253093408) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1318945) (lf 1144019867797536832) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 9298167925027583557696) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 87970459942926) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 8560289146082511536176) (lf 3195139) (lf 3195139))) (node (node (lf 15503532199) (lf 126455112319016) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 1153019920428040206) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 8781695092272004923406) (lf 16040943843) (lf 16040943843)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 123156980039726) (lf 12416524453) (lf 12416524453)) (node (lf 16040845519) (lf 15570108467) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590605) (lf 127554087092256) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 148437157003279) (lf 3441023) (lf 148437157003279) (lf 148437157003279)) (node (lf 483379) (lf 6862999529118679597084) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 122057803939920) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 8781388854094412939290) (lf 16712114357) (lf 16712114357))) (node (node (lf 10478164998020038606860) (lf 107213927809064) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138001528627387) (lf 1144031964640034902) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843297) (lf 7305649320498383061004) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 9445732852826087604256) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954585) (lf 1144037463741677664) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222010401) (lf 9150593984532266614870) (lf 35738222010401) (lf 35738222010401)) (node (lf 131407277777123) (lf 720654011073822734) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162395) (lf 9445723866517553774662) (lf 3162395) (lf 3162395)))) (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 125357211287616) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 990890334647713818) (lf 14295916691) (lf 14295916691)) (node (lf 17114718415) (lf 120958090969136) (lf 17114718415) (lf 17114718415))) (node (node (lf 5838725143) (lf 12483387450) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 1135017067730141212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057693) (lf 1153057309192093790) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 999883785980477466) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224588) (lf 139651064365182) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311901) (lf 954873083842953262) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838161) (lf 8560136003903971360780) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808577) (lf 990882084149657636) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15235080355) (lf 98966515908636) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 891789696731340812) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621361843598311524) (lf 7305703364793423233038) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408169) (lf 1153051255569743952) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 125358687682646) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 1153019921635999776) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753462165680) (lf 122059079008326) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1269787) (lf 16912572540) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 9150539910550412492830) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 87970325725196) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816747) (lf 8191093047033168429088) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282383) (lf 109964048818240) (lf 105014166282383) (lf 105014166282383)) (node (lf 103915996946589) (lf 9150539925943575281722) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772475619) (lf 8707854071681992327180) (lf 15772475619) (lf 15772475619)) (node (lf 17249050873) (lf 8191246178216592326704) (lf 17249050873) (lf 17249050873))) (node (node (lf 125906229436549) (lf 117658348077086) (lf 125906229436549) (lf 125906229436549)) (node (lf 179226167271430) (lf 1071955127001006092) (lf 179226167271430) (lf 179226167271430)) (node (lf 136904835670185) (lf 1044913185855504398) (lf 136904835670185) (lf 136904835670185)) (lf 3424565))) (node (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 35737416622121) (lf 7896161310237346398232) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120868889) (lf 999897535378866224) (lf 8120868889) (lf 8120868889)) (node (lf 1859763) (lf 127558247841886) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 109964250284060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 864793394579767354) (lf 12416622761) (lf 12416622761)) (node (lf 12913288357932669026334) (lf 8117261023746805940236) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 139105067049149) (lf 8560181050895361425440) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 35736342749209) (lf 123158725681248) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 1035944475950366804) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425509) (lf 108861181181966) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 8560181066288524214332) (lf 3547567) (lf 3547567))) (node (node (lf 15503581351) (lf 12081004596) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 12013797408) (lf 1695939) (lf 1695939)) (node (lf 68726792478821) (lf 90170288537626) (lf 68726792478821) (lf 68726792478821)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 102266661453876) (lf 15637881001) (lf 15637881001)) (node (lf 22549364817) (lf 15838576691) (lf 22549364817) (lf 22549364817)) (node (lf 1957999) (lf 96768029491236) (lf 1957999) (lf 1957999))) (node (node (lf 927837190347636870) (lf 13087473688) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1532083) (lf 7084387479601361141788) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 129754385449040) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 8117360110635189665818) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914386186381) (lf 1116999921246863400) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 1144037462198173792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 8560027917512914272268) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578824415) (lf 7305703376888051138596) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123708011454621) (lf 1135043454868357240) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 9372081019704308629600) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608413863) (lf 8707583856803861233678) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293467) (lf 999920069864292432) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 14228717652) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 1062947928685772826) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248936173) (lf 130853695766576) (lf 17248936173) (lf 17248936173))) (node (node (lf 10268893319) (lf 1638539) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 6862945487022662680606) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 5903597691702104670220) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854497302812360888) (lf 1153006175592775706) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18144022421519) (lf 1116999921649516590) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472891) (lf 9297996781644673400884) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490653) (lf 8560181039900245147660) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889394241) (lf 1071946878650286116) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 55528894308389) (lf 116558702215196) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 98415686582284) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712016103) (lf 8560081961807954444302) (lf 16712016103) (lf 16712016103)) (node (lf 3195179) (lf 8781650099156684619868) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13490135175) (lf 3309933) (lf 13490135175) (lf 13490135175)) (node (lf 131403519221927) (lf 126458870415456) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951382) (lf 98417297195044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056437) (lf 140750776959046) (lf 2056437) (lf 2056437))) (node (node (lf 10404224882845128286226) (lf 878287699444989976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 954873083440300072) (lf 1515577) (lf 1515577)) (node (lf 9298154428528259072156) (lf 108861046964236) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16846119099) (lf 7305703374689027883040) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076303) (lf 1008911878976176192) (lf 122606218076303) (lf 122606218076303)) (node (lf 7084401006900703232156) (lf 963880284305670208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 8781650055176219508748) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 999895880608383024) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412526037914533249156) (lf 138549069316126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 806229005224329230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 8191345238716696985614) (lf 8255283307) (lf 8255283307)) (lf 3408183))) (node (node (node (lf 147336437276676) (lf 3449251) (lf 147336437276676) (lf 147336437276676)) (node (lf 167130062790696) (lf 8265105198911463276568) (lf 167130062790696) (lf 167130062790696)) (node (lf 1549304248956256280) (lf 108863664291910) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389599349) (lf 140753058660456) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 1008911881190768704) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 9445426597056309575692) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 990879885126402080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53330676293661) (lf 136352865214584) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 1026943873765376096) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 127552879132686) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 8781695117560772362300) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128487) (lf 14228488276) (lf 57727649128487) (lf 57727649128487)) (node (lf 1794243) (lf 12013928496) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517284) (lf 120956614574106) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 10920940896786848227366) (lf 17047060606) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8634058124478226382986) (lf 1466448) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127639781) (lf 140747824168986) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 918820095354028164) (lf 3391869) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953460911) (lf 8486258964412544385052) (lf 12953460911) (lf 12953460911)) (node (lf 6241869851) (lf 1112510067527876678) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 6493992588950267789338) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 109964250300446) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 123158725492832) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 8191075021639542636556) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131196) (lf 8560280130087163756576) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756967207516225564) (lf 1135024766928781398) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 8265105231896812109908) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 6493947546356924235790) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211535) (lf 1062958370958999622) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 163834346553378) (lf 116560715481146) (lf 163834346553378) (lf 163834346553378)) (node (lf 22549364817) (lf 15973376110) (lf 22549364817) (lf 22549364817)) (node (lf 1648386740300103726) (lf 122056797306916) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 10109185075051814371347) (lf 13087604776) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 93091568025198314593337380) (lf 9298023790048298139676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 140754065293392) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 7305757414586021543962) (lf 1040503) (lf 1040503))) (node (node (lf 121508719763613) (lf 105564660129856) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 9297969756748374245422) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 8117360102938608271372) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881518900173848766) (lf 8781442902787499622436) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1008911880453062808) (lf 1144052856904466556) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744801) (lf 16577036300) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 738668409583337486) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178785) (lf 1044957166320730192) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763625100) (lf 17047289982) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14765695186) (lf 891811143248035872) (lf 14765695186) (lf 14765695186)) (node (lf 17248919785) (lf 122058407919676) (lf 17248919785) (lf 17248919785))) (node (node (lf 14429708439) (lf 14362894422) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 1008900885134966814) (lf 2023609) (lf 2023609)) (node (lf 123709890977949) (lf 8117206980551277395980) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615675) (lf 8707863086577828479002) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798358) (lf 1008913530995081268) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021037) (lf 9298167918430513791028) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709958095008) (lf 999876089399083020) (lf 123709958095008) (lf 123709958095008)) (node (lf 14167680481138641207360) (lf 8707863092075386617892) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 99517413499043) (lf 138548935098396) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 1044912086343639052) (lf 1859779) (lf 1859779)) (node (lf 15638241481) (lf 8117459183229922230286) (lf 15638241481) (lf 15638241481)) (node (lf 3178801) (lf 8781713149551467921500) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490266265) (lf 3309935) (lf 13490266265) (lf 13490266265)) (node (lf 131404458745999) (lf 136354743648356) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885333) (lf 1062947929356861476) (lf 8120885333) (lf 8120885333)) (node (lf 2023651) (lf 15972810832) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 1134990678310223896) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543145) (lf 109962841129006) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 129751768203276) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 8707655924293503942688) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140627843104918) (lf 1116999922857476160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 9298113881832055013440) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430971941) (lf 8781713105571002810380) (lf 59930430971941) (lf 59930430971941)) (node (lf 17248821441) (lf 8560280138883256778800) (lf 17248821441) (lf 17248821441))) (node (node (lf 6912548903) (lf 117659019165736) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 98415820800014) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 8781650056275731136526) (lf 16040960235) (lf 16040960235)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 101716705222821) (lf 13423198254) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972615) (lf 14765416540) (lf 14966972615) (lf 14966972615)) (node (lf 16980484301) (lf 108862389141536) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 837764099160358940) (lf 12953460905) (lf 12953460905)) (node (lf 6107586587) (lf 1153030368271532102) (lf 6107586587) (lf 6107586587)) (node (lf 16980582645) (lf 8117306067439661121562) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384602653) (lf 1134993976845107230) (lf 51131384602653) (lf 51131384602653)) (node (lf 8254873627) (lf 138551888281724) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918371161129118) (lf 9445453618654073847820) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872510601273245884) (lf 8560289137286418513952) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 106113677910173) (lf 1117015865977405536) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 9445426598155821203470) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326223) (lf 8560280150977884684358) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3244381) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 138550948364346) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 806241100657721370) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 103365904662576) (lf 17114718439) (lf 17114718439))) (node (node (lf 945853788618670227) (lf 13087653934) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702859493557) (lf 1008916278163537948) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725718605853) (lf 1153042462899437660) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089207) (lf 8560181047596826542106) (lf 2089207) (lf 2089207))) (node (node (lf 990895282853224602) (lf 125357413204068) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860061) (lf 7896071250339426730030) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 8781442889593360089100) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841377) (lf 891802891542118436) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 811043) (lf 92369446043676) (lf 811043) (lf 811043)) (node (lf 141300197728433) (lf 738667312688955404) (lf 141300197728433) (lf 141300197728433)) (node (lf 57731273498665) (lf 8707601871202370748430) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227941) (lf 1062977062656868432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 999887084515123232) (lf 1761367) (lf 1761367)) (node (lf 140753462198504) (lf 140750105870396) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10805780631) (lf 15436636262) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 8265006123018195828766) (lf 1564839) (lf 1564839)) (node (lf 139103322218701) (lf 8781289767206029213708) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599019) (lf 7305649331493499338784) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326811) (lf 109964250529850) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557073053) (lf 8265006138411358617658) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 1152998479011381260) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969537) (lf 9445804912619148918820) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125905692598437) (lf 102265185058846) (lf 125905692598437) (lf 125905692598437)) (node (lf 178127595274244) (lf 1062926485860220940) (lf 178127595274244) (lf 178127595274244)) (node (lf 16712016073) (lf 8781541969884674048014) (lf 16712016073) (lf 16712016073)) (lf 3326257))) (node (node (node (lf 900812294652477572) (lf 3391859) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 1071961176731410574) (lf 7084360455804573614104) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120885273) (lf 98418102501424) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 129757136912476) (lf 2056403) (lf 2056403))) (node (node (lf 120407060603027) (lf 878300893853155356) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639513) (lf 864790096044884020) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 6051225687487578062860) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658288700) (lf 8191201133424225517600) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18144022470681) (lf 1144021520621748288) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341807) (lf 9371954901322555981888) (lf 4228341807) (lf 4228341807)) (node (lf 7315693605) (lf 90169483231246) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 8781650074967428808752) (lf 3227907) (lf 3227907))) (node (node (lf 11745419427) (lf 136350717116456) (lf 11745419427) (lf 11745419427)) (node (lf 1794253) (lf 10335182874) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 9445777878926756741134) (lf 16846282987) (lf 16846282987)) (lf 3195197)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 136351119769646) (lf 15637749925) (lf 15637749925)) (node (lf 14966972559) (lf 15570722920) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590573) (lf 129753110380576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997190170861574) (lf 3277185) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 417827) (lf 7084360458003596869660) (lf 417827) (lf 417827)) (node (lf 16846135515) (lf 135804584968272) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 9445471640749164757018) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223397517) (lf 878307491728326696) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 1026943871886327904) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 738667310071709708) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634616894) (lf 8781695102167609573408) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454623) (lf 1135032463510175844) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221944865) (lf 9371954913417183887446) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108608643271) (lf 8117288046444081840142) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195163) (lf 8560289158177139441734) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3162463) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 136352327729216) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 1112510064575086618) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 122057602613296) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517438318590189256710) (lf 13087752250) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675520925874) (lf 8486529180390187106332) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718556701) (lf 1153051258992459884) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034793) (lf 1044919782925271066) (lf 8658034793) (lf 8658034793))) (node (node (lf 1302559) (lf 837765197531136046) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 1008916279371497518) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510223393) (lf 891789697402585100) (lf 6510223393) (lf 6510223393)) (node (lf 70927023611969) (lf 999889283538616356) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1017911383462019235) (lf 102265050841116) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7121298999747529801888) (lf 891811141905858572) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361843598311464) (lf 792711605111881742) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3457321) (lf 1153052355081388112) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 3154436111) (lf 136353804124246) (lf 3154436111) (lf 3154436111)) (node (lf 122609976631447) (lf 846775147242684452) (lf 122609976631447) (lf 122609976631447)) (node (lf 140753327947952) (lf 127556637229126) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 8412724190796216795166) (lf 2023591) (lf 2023591)) (node (lf 8265136760400524181660) (lf 90169349013516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816731) (lf 8560027928508030550048) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326799) (lf 109964250579008) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971885) (lf 9150593969139103825978) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 8781641047976964751372) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751841) (lf 8560181059691454447664) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6641602578041397330052) (lf 123155906297886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 179227241013254) (lf 1071933685114978316) (lf 179227241013254) (lf 179227241013254)) (node (lf 9150634525732254580904) (lf 1062927584633421838) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473717))) (node (node (node (lf 1171595) (lf 3375481) (lf 1171595) (lf 1171595)) (node (lf 1369129474381430824) (lf 8265096191712208519192) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120967193) (lf 891816092325429308) (lf 8120967193) (lf 8120967193)) (node (lf 1728691) (lf 129757271130206) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 954848892238331932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 109963646435386) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357932668993566) (lf 8191048000041778364428) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141304224653533) (lf 8707755003485306273824) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528793625) (lf 125357748936804) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 1117009269243183188) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 9530114062) (lf 130307497681061) (lf 130307497681061)) (node (lf 3383707) (lf 8781541995173441486908) (lf 3383707) (lf 3383707))) (node (node (lf 15503515783) (lf 12483657786) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 16577200160) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517284) (lf 96767358402586) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 105565196386356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 22549364817) (lf 15839158380) (lf 22549364817) (lf 22549364817)) (node (lf 69826438324327) (lf 103365099356196) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 927837191354310794) (lf 10470121500) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1466531) (lf 900822190524940316) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 135805524607056) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 8191147086930162090010) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572230797) (lf 1135014319756378152) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126003273486450842) (lf 1117019162968784998) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338129) (lf 8707601870102859120652) (lf 6510338129) (lf 6510338129)) (node (lf 140203773386943) (lf 792723699739787300) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454617) (lf 1135043458626453624) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241712) (lf 806222408020246540) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143526599) (lf 8781370833098833657870) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326235) (lf 1044956066809086032) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1543626759) (lf 3293535) (lf 1543626759) (lf 1543626759)) (node (lf 846773498580074636) (lf 15034024032) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 738678303241830432) (lf 1744981) (lf 1744981)) (node (lf 16040960177) (lf 140749300564016) (lf 16040960177) (lf 16040960177))) (node (node (lf 14429659287) (lf 1638595) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 7822176178857304195102) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 6051171644292049518604) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284664) (lf 8560280126788628873242) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 34636831121423) (lf 1135014320159031342) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 7822284277342989189172) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025212065) (lf 8707754992490189996044) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926620958785) (lf 1153011673150914596) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10773348921001831055364) (lf 117658213859356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602264933327044768) (lf 990890333708189708) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15638257865) (lf 8707655914397899292686) (lf 15638257865) (lf 15638257865)) (node (lf 3244331) (lf 9445732885811436437596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13490266247) (lf 3342701) (lf 13490266247) (lf 13490266247)) (node (lf 105015240155279) (lf 136354475212896) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108003719927611542) (lf 135800692539428) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007267) (lf 14764703824) (lf 2007267) (lf 2007267))) (node (node (lf 10404368998033204142098) (lf 107213927677976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 1026930677478359080) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 9395896332) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9372081034554964132026) (lf 792721500716531744) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 1008913531800387648) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 1008916280579457088) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7047258211) (lf 9445732841830971326476) (lf 7047258211) (lf 7047258211)) (node (lf 141304224555201) (lf 1044931877553176624) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412526040113556504708) (lf 139648580960286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 806232303759261710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893035) (lf 8560280120191559106574) (lf 893035) (lf 893035)) (lf 3424567))) (node (node (node (lf 17985282052) (lf 3473785) (lf 17985282052) (lf 17985282052)) (node (lf 106114751783085) (lf 9150548914451132366872) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 135802974240838) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 130857722298476) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236557) (lf 1134992877333479452) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1116998272247857216) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 6051252709085342334988) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664527037) (lf 999887084515360800) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53330676293657) (lf 138551888011388) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 1135030264822464608) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611234) (lf 129751902421006) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260685) (lf 8781713131959281877052) (lf 3260685) (lf 3260685))) (node (node (lf 31339370061861) (lf 15033794656) (lf 31339370061861) (lf 31339370061861)) (node (lf 1925315) (lf 16577331248) (lf 1925315) (lf 1925315)) (node (lf 200119438647396) (lf 122056126218266) (lf 200119438647396) (lf 200119438647396)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p29235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a246cce3f004a100c1fd88e72142144c46c87350d6641fc468908111a9239e488890f0e6a2434356908120fd22463a48e3f02d2100c1fd850f2142242c481873712211d260b4840307f622440b6807900ea2314837853d025905a6012816d00f201dc4ae87490ea225a44c8817911ce05a4487495d82da2574833802511aa41f60b6907d0a99257671f853921062572840c3051fe9224628788c482ef01e403b837f018e058a098c3810ea60efa012c131119222440128177113500964628891026205b401248c582da01e403b8165214505de03b816d00f205dc451837f02c6031c23688c4804b0bf401280d294f7136c4474025804a008c008801907f602fc53d4891826205b446488b9210205fc1cf889b0ecb02ec06941318eca04c445c47658eca22440b69095214a0ef444f834f115142960b7889aa12b22440b69095213f0efc16880d2a12b224471f82ff05fa1d9485088d111361cb446c84fb1d3b11bc46247658eca228a448c1310ece22e2447c07900ea42a4678810d1d390c4614a80d706211fce14a83108ecb04c40b6807900ee059427e87f3118a22e41bf876502c6234405d846f11351fce0b6813102f622e21cfc07900ee0ba616282c102c505ee03c8077212904c60b681311c7e1cc40bd906711b105ee85288a282631cac852909f02da01e403a80771146419c0b284e111b21a9c36290ad06da1c5c44d888f02f60ba4448889f0fe604c4191839ea15b01e40b680770176058c855c2c101a542a607f81031a4d429e448888ea14b427c1c7816d00f201d409b812d20dd427e84f90a50a7a38fc83f87310e76236446886af204e173c45e50a5a13e428e45190a180f201dc8508e9f027236ea850c07900ee04ec0a08d86a13f05b403c807720ce059429e8e3f0e6223624b2d05712c94276246814501bd426e0ce83bca133110c1e55089a11201fa3fec8830ff9425e81783cca12b0dfc1df82c502c5424e7ee8778a12300cc847d08b00f9140e2ea8502a11b01fc845c3cb21131e0c3f88804a10f0e2413482d502c5421640488750f111fde3fb87f91119420e0b68079004a008c008801907f601dc84081650a0e0e340b18a7b119205fc44d5081914605e4464507f914605d444d47d590fa1f523f3c8910fcd239e4c8817f11cd41f6268906f913e41bc4514ced80f201dc03a8d0719da051465e507b9172234439a88d8a0ef0df483b5079a0b20aa2824c6ad0606412283bc1eb050609a283ac6ad0b9a1af2839c6ad209141c617d8381051e0ee2832c1111c911f661c390648eeb1dd43ec42a985260aa2837c17111714116268819d208941b614d834d05e61a6c15b504580f201d4822506b828a37ca834c8d50e7622e23dbc86b0f6d419e03c80770a020592832c07920c70a7436c832090f721f443d42bb85360aea828c079053a4142830c7b710d621fa82fc29b05e60ada82ec60d03b9416e07f8df8a0b31f4c43c5057a0ae264439d895ca0af1ce439f896882d302ec1c6816282cb05941688168a0ab37e40838e44a0a71a6c384505186f60c62427c86b109d21b6356869505f21af23bbc77710da1962827c5510b4d1f4e44487d2a09b1b6439247db8eee1f6c15e484991222122825c1f50c6616a2824c68f0d79411e0868df2a08b0d4c09850438ce20b6a820c69f057140fe08380ff1c25268614e86af0db219e215ac29b05690ae614d82b8933b26744d0873112c940f639e899c84df177c2fd426d84da0b3c137503b836207e281cc431089140de24c80f48e1f05340a480f9053a0c6c33282da85670a6c159470b8e1e19743854a7f8d5a1a4453f5035853a0c62819c6ad206529f63568a7c8b131ac40f885570b49160e2c1865f0b110f062218d78877b0f0416083bca0670c0c34986c090a71a742bf47738ee6214a818c0750476103401d8088a05f21643ffc8750ffd40b616783b8a0570bfc36148258ffa220c41243dd87860f72814c6ad0a070c0c361444d8d6618ac20384370a061b5c22e82d10e49111e223866108992a06116808883db07b42d44a7f86061b0253dc0bb0172142c201802c94ef29dc53d8a7f08ca2a02813c3050d8529f618286c094ef29d453e846714ed29d6235847114e9409603b809ca04707d42a885a4a0431a4435d501f818e141c1c6845d0cde1c9280ec031203701fc13c90198ef6220c3e4501780ee026c04e806d00d6031c1c483011fa5405644087baa0271de43fd83cb087e020c07e84dca02301fc3b8c77d0ee21ffc1e6500f8aca17e2806c8651061402e2b783cca01315bc01a83cc8f871dcc3e150078bce101a802c8411005070601a83cd0382400e40187b190821ec2800c49b0cf11ef644187bc9fff010c7fec25501253fee0498fdb9fb61ef27fcc49f080d3f5e0188fd700fd3fde2f1825304453fd634786be9fe700d4100856b037d3fc6036806b1fdf0c0410f4fed911221ba403c881100d3fae2ef85f89fd30af43e888910fb53f9e108806c9fcb1eec44087789fc7010c0494fe1842e01b23c2c8810f093f7e06782da9fbb22043ca4fdb91061e1a7ecc85d10821e027ebc1bf0efa1ebe43a87ae9fab159c2fc4fd38d6207b416d431d870e1b6418e4b898832028253cc47108ee11ac53c45c383da170c1ec85a694f329e45c48fd1817e11727e7c54f0b2107360e181cd0059) (ReplayFast.packedGroup 6 0xa9a155c29305551b4e14e86d28fe3105485047ed8ff21fb23dcc7f90f711db643e876c85e31fc417847c58fe21f123cfc7f10f3d1e3e3f8878e8fbf220c3ef400d910600323d1c8430f45211643588469083222443740a79112029a41bc889110d20a644488448f4322243d048279082226240ac865112d204e4328828816f21d405b476f90ea1dba408c875104d202643a88088f2322043c8476b91021daa407c88110c11f9644088368cb321cc32c47e190e219621f4c81307d11f7e40883e88f2720541f44791901e0fa2178c7e505e10af63f082bc8edb1f7c15e40b78f2602da053c791014d00363b6800c8edf1dbc006476b8ed60032838c07900ee0592827c117010e0fbc07a41778ec605da485c43912150c0e1819074a0971ac4825503d8d62413a81bc75320e140ae03c9036a03f1abc80f50278d5a409a810c6ad2041408e356902a9fa31ac481141ed8d6207b207bc07901ed03ce03c80f281f301e407c40fb80f203ea1f0c3c307c1026603b8098971301dc5c440a180ee0282390c6af0e410c8614e8320863f0a7418f47298d5e1ca2391c6af0e4503d603c80f4887b0f1421e408b80ea022a046c0750119021603a80848d831ab436046bd8d5a1af235dc6ad0d751c9e3578726815f0a8405742b785360ada2d3c6b10b4d168e35885a28b4b1ac42d245a98d6216a21efc3c307bd0f6e1e183da8ab70f1c2ad41b7853e06da2e1c6b30b85026e03b809a811301d4044408780ea021a53fc6b31fa1116e359845a88c71acc231445d8d661172230c6b308c1014e20c80528cd719ac81e45cd8b9a29fa41ec865107916e635b85b8a21f10442035101892e4402886c3eb07ee135a885c25b2075442612d82da90cf210443351078e26189a882c0330ade4042881c04b009a0b6a837c075081641ba85ec3cd205e17e27f6c0750816049485e47dd806601f43c1c7830fe2208c2104073843601c6038800f00e5078637584bc83b30af432c8fed0fb902760f0801503b1014e03b805304ca0272880c4950cf1438601990109dfb087416d4e859d0a042c8704e859a060414742479d8f861e723f1c2bd0ff21f8a3cbc8830f2d3ace7598109021e3a12759cefd02023aca87fc039042e07823bdc8830ef543f61e28406a1f70e74727431d853a0c72418c83110ca200287cc6d70e4943de37585faa00b01fc80c827c8f7740143dd50f5858209aa879c55d03b943c637386eb1f7d43be33685ef0b4e18e2876ca3b14661ccc51b50eb81a60b0c13550e9872e09ea873ccdf0222397a3e7c7f10f9d21be4378658a1cb038c0058226a1c700740ed47a590861e92870c10119e5437e01990dd8aca404286dc52d0975436605d8910a1af12ec86ac82d1035434e852900e90af215c441881aa1a3092c13d50cf8886424284bd00f0aca425a866c03309b6135407e843f211d401644087fa90bb217480283c8a19707ac135431b853a0c6a3cac79511021e9a864c0492049226e249889aa18f012401b806c8f5b1fc43d6409f80ee027a862c397030d3a762a08e9ca1871c7c28750c18072034410a80728c5b18b420346d38da60c6a85fc3c70cf142f601b80868fdf220c3f750bb85fa0eda85cc565079942de28d84bca16b405442a50b38fe21e0a3d5c8650f5542c63e4827aa15f1eec44087c6905b220c416484d909a21f444a445f8d66117a856c81b215314dc21350a590ae220c82650a38926143a850c4930e3214f4287509f8a5e109a84ac53b084d41f603a907ca10f043c25e508380ee41f2840c81b20ff14d4213507d8092026a83dc40b00ee41be0928086a0d3109c833c27d20af1f34410504d9036109a822c3ef07d61acc3578508a07b0b2c33a85a4a03b049c0d34ff5854607723cdc8650f353a7638c850e94f709a431c49a5840240724cec96900fd26461158290876b1bac08885fb1fb202021d3c3a7076a0b6a4c6c3ed07e625b6150829f005925a67ec85fa92cb14a429b8f0492bb034403547cd90821f32492c92512ba147c2948fbe92bb24947d285171f59249629085350a563e72488c06d00d60c04069490f82a2055416d490d8a62109a288c84110b9143628883f70a1918ae31a862b080d242e061845c92071abc1c3904c8e4b1abc39248ff85360bdc15b4319853a0c62473c99d11ce25a4396896c91cf1cd439d89a491b3259482b903d1319231683488d0913714fc26d4817902e0fa2447c0330eaf107c3a5c3cb0e931ff440d46c3806601fc35fc41f0a071e0c3f8882286330e1418c43fb87020ee21a9c6ad0d7d05ee356850282ef1ab417f85cf0d8505ce35686c282d323ac1978924804b009446a817302d205b41a98177077905ce0b9816902da1d240bd817787f605a40b6874b02ee23123a4c3fb004a100c1f98a7b11fd0fee01288d502e605a40b6875f02f705ec451417382d205b485083fb113e05cc0b7888f1192226c29e82fd213d0fee8508169004a0fec0b6817711aa0d4c3a583bc87f705a4012904511a905de20183fb0a1e05dc284439f9106215a0b4c1690e921d5c0b6807900ee100c0b283fb0a12031c1cf88c9117205fc069889a8eaf009446a88d90e9201e40b6807702ca13f41cf816911ce38fc3ab88d11d3a226a473c72b20f61ab47fa48d9a15a1d22448c07900ee421a3a4c169004a1d2444888d920fa)) (q (ReplayFast.packedGroup 6 0x48e601992389fdf01ac03681eb1fdd49ee01b91cca4f304a4118808a92d325a40415277823640aa8b1cfdf22c549d620c9082a4e720c425f51bf88a246fa938c44324df0f2c41884baa26f44dc07a526d8bbe089a935c52908861d5a934c03300f9449601b912521911f863db87e0a39b10348e6526788324322932c1e70b5e0812931c1d703b6171443652618c6607d42d2525f893e03da368c02d12da07bc16d46cf8d9e1b44203525d86ee1c5292dc5ad0ff14966007801d03bd495e1338155013d495612982248b330f8c0278598a43700c42b3921aa4a71b2c3f952518d0a12dc377524f80aa104c812524d8d8a1c525c2c62f0e4d2e0632d866908912b8e1ac88fe95c31a6c47f4adf97022b8c57085ad15bd2e065c285b30b622e025c2cb850b5e2e0a925c7ff103a1082924c421245a024a923c6cd0e4942de24090b6a48b124c20a8406a48700c403f5241a14248fe9118420a47b135c26f847f0dc248ee3c888550bf5211e01d8846905306b40f482228faf1edc3eb47b590521ed289ec53d2279140e281890ca473043403e52378612126407c52358dc2136a89ec415227947863de877b0bbe1f7c03f847f000a478407c52338f7a1dec2ef87df010201fc06c8005044d48c61f4900d097148be836809ca27744ec40c522d8f1e208a915c791103148a609c8090a44f206420e52258dee13520dfc1ab037d488e404881ca4434354260521f8a2248764108420a43717e47ec807ea4331084281807ea42f121c3ef521584f20254909c7850f8d484629e84daa41f09443c290151ffa483600491e2a417103c1ee520985ee034a903c49f02d548163fe83caa4071e3c40b40a184960282900c0350886453a8ffc03523f947de2ed91f72389477e2ef88170f3e1f148ef5003a00606fa8fec44321b620c41e551fba21247e60af809aa3bf477c06f51f78a221e4a8fac0350ade0f3a8f9c5df0f2147c60218090a3df151c4eb51ed9002403486d51eb8f1e466a8f4d07d071243228f3c41702c241f28f2c2550129478e2ef8222a3c30c24113519581f2465407a514fa29e0f2a438c413009e0f7443883daa3bf002c11151dd8816047c043514f9062453a8edc2e50d71476612c8fe2a3af0b5413551d58f760f328e9c4db09ae1a643678678870f1b641c38722a3a33fec88b51cf882e057483e51cd846a02228e5d1171fb63f8a86cd0d900d5472623283d4a1b7110c86d51c783e2155c0db51c58ade46628e1c0c708c120961e5882508f13bf61068efca23f3f7488f51c18bbe403a8dfc0ff091a04ec279883910761e5c40480df000e0f52884c09b221240928dec10d219d46ee132826705b546e60048ff6a36f012483a51b582be46ce0b082daa2130e2488451b1807201247f351af8872117a8a7c51d229d028609b80a0a35b115421e51ab839200b28d4c7ed0cb1469e09d848d01bd46962f18222a347225c28947db803a0772103c7db0f66081a8d0c5df044e3f94040519f9fb602528c8c3c32321467602c82daa337050404851998bb617e28cbc5e71ff301e47fc5195870a1b4a3b8c77100f916662088598861f0944049430d806e021a0ecc30d061e07628c9c40d047600ec04651918bce443a8c7c40d046a022a8b8c69522e145f68be8fe2a28300e48a0518d8d2a0ada8c0c4512301462e036801d22f546260a28094a30f055c20b9082a30b1064029890f2105460e2a184da84c7106413151818b1a0f4a8bfc033202315ac808517d8f0e1dec03f517b83ae076c2be82b6a2f311441ea51178bc606ac88b5177a20219e42f58406a2eb178c3ef51738fbe20e28b8c2f906a545be01381daa2db0be415b44a1894219e28b5c84b105215ca87ec6fd0de2440487e8678a2d30e0c36951678f0a45728b2c41920f9448e09b9122a2c7220403448738f021de43e1878510e545863bc8082a2bf0e1c36c8728a2bb09447f1515b909e0af28acc09b00a20b6a8abc7af0efa020a8aac43108b9454e3248584a2a31a8447f514f890212ea7efc0d11fbd453622c80c8a25f1204897514ba16601f28a4c8070ff5451e2b583cca28b1a643845143807608b40425141842e01a289fc44714a144f638c8508818b0304062802ca2771e140485139887e0f2a89bc14d01f20c6c369866f226b197422484dca267025c7ed8222a26306ac111512f8a2e12ea7fcc4151ff144b6027802ca2571b942fd512984a2449c3c38092a24f177c3ef512587d6021a891c24b013144862b790bca237446c111511f905612ea88ed10300d1446e3e288168aeb06cc2ba51199082212a88bc259044544560d8802ca22717ec1f384bca223168481d486b893e21aa877c76d1129430e2438790a14316341eb480b87ae1894433880aa0eb00e4108806884c7098c812501780660f2a7e7c45110f9165620883da8aeb15d42ca855a9d3b106404f4a81882601540504a7580fe0004049489984a2089244bc6d9070e0c6a444c145213a221e00380909107176c12a86268b3316641ee48818416086416d487d80860f5243ac41300aa026a439c0930012088a387c0790e1d21c60249016889b18d4226486f8cca43ba435c4151d39219620a90c290c31a84224484780ea2a02421c47714e91fe63548fce8b271aa42c945918d52164235cc6a50d711c5e35387168e2b1a9c38a42a78526) (ReplayFast.packedGroup 6 0x1cec1d0505985ca41628a6c48725e9429e81090a68e37150438d4299806a451a02bc0572299029e14c80a6a6a310349c2534b85ca4d7235ac0390d691b2e1b6935086e70dcc36552df8b5e4b7a950c41125414ac62a192b0a4f3102c93c525386e6494a92bc41924ad21ae0a7886aa653102c994529d86964d2a571c2f7253917b634d8ae28aeb17b42ba490b8d66242a181c691060529b62f18226947729ac51d873b14d94e7e2f18296a73b1d241e652f98f02178c97c4297852a0a5c113539b8932046c26d5399873a09ea9c4c70327114e5e0199218a72b1f0c9365393a4960f329c8c4ab0bed4e3e24084f28edf1dbc3c4535780724d5a9c6c14d074a068a9c5d10300d54e2624c812109b94e1e0a7849f023203d29c2c23d01114e0e291845109e54e062578790a677010c99d8ffe9fcf00e47f3537f806649aa9bec8190f0a206c3de8251241a0c3a9bdd291244d4de607a83f701354dde7f987af0f7d44be221912e898b13142035375887e2e2a9b9c44f08f54dc624486ef8eee221437750bf878a42fa9b7c777110908ee11d861aa6db1a4c35d47cb8f5e1f2a9b5c24713f5400e80183cca1331ff484c53698862116a9b3c4810f214d960248262a0b34d7482c8b94a22b10340464eef8786016488a4e839d06051477753638d8e1bba9b0c67f0b664d7e17686b88fa31f9c3e8535b8dde4d5444547f780f201d403b935a8ddb1a1c15443a185d619f419486c707421fdc376535d8d020a9a15ac69b05691346268854ca6b732fc09c8ceea6b3008c00893578422076a9aac7d505514d4e1c58726a6a31cc438bc6c50e2d429e011801122e240a40ee47f582064bba3e9c6c506da1f443e98775214e1fd4446871707421474377534fa02a3f74112822107ce002c071519fa33e445a9a6c6fb09b51b2e36587168edb0bd434f81d105710be634a82f88d8300fc020876c87770dfc1dd42f985f21b02448c89111594d2e350905ea693429c3d95347870640d2570c07900ea04ac0cd813308060fcc17b8127056e2b8435084d4a68b0f0c1e292be8e9f232c464802c87f70bfc3a783faa687052c08b904f010e006c9a0c3eb01354cfe35b8a5ea67b1a4c53e471b8e360564287533ba10a428299cc48706164bd43ce9254a66f0c0416d533582f6409c0345333812a484c13d533182964592997c039055a08540eb532d806e4baa995c27905ce09ea994c12926294c9e08f808ca64b01ac2e98068a64706ac7fb47018e0219e2990c49b0a114c7e02a802ca63b1e14955531b861e484c13c531580764c5298cc25104f14c5e01d823701114c5611b808ca4ab178c92a5313903a42a2159c2f705654c46027806ca61f010c85050d5809244940c68098897b435425e530d8b8e160a985c03f027a0242984c69511fd438e00790e2a60f1894982c7c510d14c0e02783dca60315442d152ff8d6e290a97ec0490432082c4878098a03b0eb480e52fb829a068297cc7c3044d4bde091823101094bd6185810901c54bce20592f1823e0c32977c139030e4a4c3d341498152052407a52ed85ea0aca975c12301094ba608790c48d6b08240d881d68b6f15f42bb86788b6b1ad443685b70b6a07ec2ae809ca5cf105c04d52e5832221d2212c51908494b8e1d883ad0ca94b8637585db12d14b7e0f392dd8a9e164a96dc8950e2d47ae92590b8a017076c04e81b3056219e23cdc5df06160fa43c9879b0f86038c005926c854700d480588030f8614442b781ab0bbe070493685fd05460c2437083648117103411e808a84fb0e5c13e480d9f9e010c8f5880ca5b3121c08180de83c3043c28e848103c14b5e2ef92d588464b4e42b85f8a5a3436483e52cf900e1e14021887d0122113c945482990521fe2966c4090802180c26e52cb818e11728a5d14b10694b2641787ff0791424e849807ca44b124c29e9224a58f055c43a52c58a6e1b0a8cec05723394b0e05d850aa5831eac40f841ea21f0f0c88752bf817e117a4dfc9c5137a119c4df52bd801e1f6a95dc53703054ae64e28471138148fe91f83d68303060409b8b88a417009c0ee4dad8a4e107a57cc7db00d12bce5798dad0aca36ba579c56b0ade37aa576c40b02520232547c45f24161172177c6a505de02cc3b64a8d88ba11b219bc29b066e2a3c579832f15192a4e22e83e0951f0cdc196832b15250cde14e829b15f22bb419b8a8ea55f0a7414d92ae95eb049c1b14aef95de2c04579832515f12bbe95c8af5065a2bba95cc32906662bb295bc0bd017200b295ac749083d4ace019807ea563049c37d84d8a55f049c1d886fb06c14ab60e586a2a557206421048899fba1e1444452a98f36207a953c7af0f311dc60198770a54b010c92452a383ba197c15b52a18b3e0f8294fc40107ee1ac43578638a53b1a8415c529b818200b294ccd1d0ade358294bc6c5249a1bbc94ac83711254a4e3c28094812f010c04b51db8a3e1092846c4210e920f225cac68123b52e3e3f38884971700cc8464a77820a0202421c27b08df1f3490e446d94ee11bc421846d08d22e3a421cb8b08e62e52237c475108611bc5c352918bb61e42947c137089e13da946d22b08454a2e09b850aa51300dc035528789021f7a942c4870206436a941c04307ad137e12a862489b313641f784dea5030e24135527f8a52107a93ec0ff0101))) (q (q (ReplayFast.packedGroup 6 0x82416d41eb99b207aca17942b03d726ac2d590a10372108440d88211032201ca1f824b10ce1f343de839f0bbe478c0d687df00121b2c0f58626835b177c7f591e304f24cac00481ad040a0f5c3d98849105151162ae8feaa87f499ca1f90a0a887338ca20d3d519a550fe210881b1032201c3de8821037233a47fb86cb001245e2a1ec0bb05b542860bf8cdc9daf201c85049ab99ca13ae90f91c0885304ec947424f84a645d4276862683d713ac1ea417f809201dc1e18413049e10a401b90c912da21c41f18ed71c76104c8648049078601dc01b896d10e20f8c76b8e170b0639ec7158035040215ac4f583cd00ce07ac10f82fb0ffe26ac51a881d02fe109a85ac5df22613b5e85a824b1dae342e2b28d0a9daf092ca088ed6a16b42a440d839f0ffa40248e08e289a17177c85a8005217910a61278413009210a46858d2d1a3e50e46b0859907c6359c1ee943b8842162c4108867108150e601a856b286f224c1e64429849e10a46808d11286b224c8044429849e104c024942f085216641f183dd0b1642a440d88210ffa219c80488411a4110a6127942f085250ce2b290a91a3b206c1cf8fea8853347421494318e924022a17ccff2497492c804542d8bb642f2a15d0a923db206c3fe8a81a012335a127c24f150238ec54091eca853121ca13c1090f3547b620990c925a20f8c94291cf1c16092c71c8df70aca509c71a8443090e040c8f683c8a84f177c2059329061a38bc07e830b201e4d3c42a52859c6e476c2ef881b10324a1c9ea8e3525e637da540c41320fa04dc5409427239e385c5e9c5372152206c4118e03105a1eb45e992851cdd509e540841320fa04dc9268e16a7f71d248ed524d8a6e42a441187ad17a6151c2238e6f2173110c5254bd388164ca41868bd31c952a0620990c904964b441f18039150242e440185112382385285cce152172001485ad1c117af42d48f149658a4e2592540d0a9103620841cf87bd0f9a2a025e9c0fd21892a062ef8feb2382478c2fd822504f609e42ae81a9065207ec0ed82371c91093e1278cd891271ffc989424f849e339a420c5e327f5093e1278821084e14dc66a4429a1523422127c03900921444a13924d07c6085c037824f08260f6c05f83dd0b3a177c2fd86e101a60b0418282fd04d62a0432984fd0a0e1da2127c413009249341f183db0072085c03780bf284e1f0c288845d085201dc1e1841307b6242c01681a90bbe3fac7fb82270bf615b42b08bd71a1a2f4c6ae86c71082196429b8dad11261fb440c87e527aa093a954c02703ad038e95480e2a84f1664926528f82024312926c51123823392127c5df08260f0c03b83db121600b40d491e3044e092c127928f0fe61b9c92653e988264fa2a12c56f284714447f553498dce17ea365c5db10ce1f342888253233217ec313862504f209ec99586cb26924992a0ec487283950862b788cca83f094c313523b8bb648eaa0ec1030975501ea038e42a83702ec054902aa64f102c993426784ce05845c454118bbe5042a0cc487121a505e9488818a82350449fe5415823e126426e459b8b3640eaa09c25327fd504685a9130a81f040418592550f3a4f3aa06c5110bf9502e09d848d09e550261cf87c8a80f04043cd5405872e0404185827b269e1f1a594c39706162ca2a01c11f2803126407b53ffa34a42d48e2457b8af619e29fec56f0bf14a0643a9281249d4fee1298624a7f3059c073802ca7ef0dfc1db52d1809200dc96853f5a5a636b29f9c10b1c21411e03b8049007225b281fd03f208e37f28d5c1d5235545be009916ea7e30a6c14f81dea7df01dc1e1805510ea493c2038fd10a0a0f8282dc10b20b547e6731856b1c45014602891f8a7db0eb41b353eb80aa21d40a89108a7d31ac4359805507c14f9e0a580f6a59b1024966861aa7cb042c72253e39c26044470653e18bc61ef43ef80d914d944d60a58499023640ac07b801b015a4f7c18d86d322694be6019810506164be404153df84be055404c53dd80ca01c2963d24f04be096c963841300aa01941f183dd07b601c43588a7f0cee3f7a9edc443181d4ebe2948e129e2b14642978f14a53715ac801c1ab20053f4e35883e080cb493c12f887508264d94024821b04324a6c03283dd07b619ac0638fd2a537086410d924f04be096c43a841307864d94024807712da21c49d783e10d62162494d53d987ca01b28d2c1ab234945de2049176a51f01541ed928f15014f5e9ce8daca7ab12343c85259813a49641429024a7a712042f18790841f083c9da53d1890e120475a51fb882e01248fd53cf891a04ec07053cd85420a7407c4fbf8a4e14ec7df53cb8136056c88453c9a72e30129e3c525083d4f162218b8aa787105c0ae809aa783046c0a5902b0036026a8abc21500d1128e01991571fe5128625184a0a77f0fbc9dec4010c35140e281923888fb1adc23e53bb8d360ada9dcc421276f1f1441146bf8d7e01f29dac2ad01390fe61f583f90c354ece32e866d0b094ec602a8875275e0f828acc90f22b116962f485a4a75f1acc06382daa75b0d7c0748366a7570bcc1dd53a98ad64e4a9d3c4090e06049c44d53a5901e206294dc04900ee2204032929aa74700cc9c953a18a8a068a9c2c42126ce20629aec3cd25eb1d242125003806a400a3e9c72f0fa5467e12c919e8743) (ReplayFast.packedGroup 6 0x4f9c28a841d284b206467485db28851ca60bf918721d62e9c0249157230a00e4a03821700da05540c9890f032a06c4394435783b60774158835709b211241e2843500591ca62e785c70ca6077495886fb056211243b4866f0e51501e0bf8ba727f24abc32b53f982fe01248ab91850ca14f3e03b83c30826493c43a8155121e1b440fa93af92160f82875c04922ae00e487580690786104c9f488750412411c0aa9158a2af00e40689156a6ab0df41dc52d1978a2f0c48752bb9a36504c6ae5211a30e338a8ddd3550fd13fd61e685fda05e17f2781c1a91fe9327e1cc8f028f2b040464f8795085146ce7fb90af035945ae3b383bca2270e0439350d98bbe4d2236dc6db063d42ae2d083e09e03040464fc30b279d31c60d9855a98bf19042a64181849606025c3c39703592cc61299404965f07ec0ee4a13805606cc20386cf0be110be217911893d3124c90848458bb617ea41fc6eb021e444a3e0c3e70ffa20b42fac3c90bea12e22c8c71d0dbd093e2ae83c8835b094c13d41858a9e45ac2c8417f830a05fc64f81ad0baa317a0d6cc9f049e328c63882c705b2012412981ac849f327c16382d90092499c12581ad9a16326c0699140830b05fc719817f035a093c0c28e230bab1f048044185907e0614024914113d220fc10b90c707c601248a081852192026420b80bb08c217547808eff1de611441298a128bab43241f593171c860e5c01b883f0092450404c80bb042e431c1f1841708c201dc89283f50baa25b40c290ab10892cb6246879a908b02ec16d816705fa4bcc2238547108a2cbc5968465166121161298e66907f061432845d585aa0b3c0d893f8830b384486c8599030a499c1259165083200dc024883f288e4b442a384470baa11847308e511cbe148c2288443170d175605d80c700d21754236483f826e00dc024821722824b4405d80d305ee211497991b3107e39847288e5f09024e0a8d9c5df0f86088c0d485c703b94366933824b16a106167089267049606142cc8b519a16398a0c2d267049643640c294111c451f06a128802830b16ac8b2815f239e04dc933824b083247a430e80370092085c8a080cb01a60bdc18282fd1ca230146048dfb2576177c2ae856103ba02740d482370446390c81a94070f7e1f041cb8101061612443ff88090f5606145a8846b07a945ce0d881dc8c5b12348b9940a8b3746ec5c4859b2365093e0bf8cde83d7000c7ee92d8835b39940bfc17f03d6093c0d6862d1c1543ce2439290a0c320648ed462d8c5a06b4830462d835a00dc02490eb0c5a43cc4f4c9e901a6475e16891d6a1e7012403b9125219202641fa84170176034c05d80370582059c97980e721ea00b40d48ff71c3118b6024803721d610649339165049602ec86c82170c5a211406992f305ee43ca316d0d922ca012401b90eb0176034c10b92670832012401b90eb00ee0bdc12590f30816124c316855d257517fe40185110bfd4aee2ef8feb217a4a1642a924d800a40548f1462d83ba00ac31650f38bbe43d48f18005035243cc85e50f58f8620849d7841ca1d701ac8a083e4a0c3177c8908e0894bb0dfc1a783b694b74ad48044301888638d20d6c1ad06024a124f4c2c321e90c060d689e90602296c52e4fef866641627bdc56f2859297629b841d10361ff48048e1c94b7085c20b90c90496014401b8537083a206c1cf94450f7a3dea180c03700920f941808fef24ce1942180d0c7060200dc024807725a20fac1fa8089039a02e406949e9806e19fe024806b264a0f92054c0a9005906b6024942b035a19fc854944f2156208c3d680cb009227a41f58419061a5134875809893d3032c83e90c925a2092c03381370b56206c41088230ffa1f343d69009249a4aec2e389650a8e296c4f485bf0b9e4cac2b68a5d14be499483086b8a89f0b4416a80bb22ca09ac04c544d81fa04dc0b38183023e259233fc67f285506b60d6942aa24300d489051238b8e02720d6c049006e105c99280cb219241f409b91cf0b56108440d88230ffa1eb48049123035a4aec7128df5283238b20d6c42110361ff48048819100e20843e687bd073e092c30e81ad1c4149361ce853b0311448e20b90c90842206c3de839f25a2012401b8051264a019ca22824b006e3dea7bfc29b053e07727bdc0d305ee07740d491e297a714c47b24845a3d2059c83e424f9c2e38ec0bf81eb17a650ac12781fb009242a441088230f9a1eb433f80cb00ce4b441f5830d01fa211489182788cff00dc0249324849f05fc0f58bd3249a012401b8069019650ac854881b1042208c3e688670f5a19fc1f5830d011203f442281370132092c13d8397289a08dc7bd8f7f0bc6093a422d2bb12ca060a33fc049006e01a406590c70b5647a483e813701764aec0b389650a8e03540c1818913d2171c2df85cf072e0e7452d8a5d14be153c33f936110fe21e442287a10ae6512408a524d97a6459409b924d28992f4e5e98e3aa577102c18680fd25752f4e5e9944da88e512e7158e6f289300d49355447806e102c1868089025209025e9c41720fa04dc8e78bd2a87f1634420542b8ca2436620c83e525a1428614d829f0cc619d42bf81dc93574e0c228848b07a9212621087498e920a620f5c1eb19cd0f561e983d50002011c1e683cb0ff21a24220911890530f9486c47b3842a)) (q (ReplayFast.packedGroup 6 0x397a365c3e32621178601985e08c473f7c88e45e188860444847459b82224b82229c81b087e48121eac30b020a4d3c8b0424d8886384a0ecc6a70d52188a0c0c4990242136a0bfd3e9190d057e95a8298808b4cc402240cd8b323c9a022ce33008a500205bc04922ae00e48c383c327d2411c9e74045808a05fc99890e10ade00cc03f87790f02388c2b785610ada461c7308c05180e302460593431cce4a442f086ca808b05fc02290e0814b3ce42cc8f2e808b4cc47329331008a15bc711404582fe43849988e1102fe4cc40229401006601fc3c087c30f9a14442b0856d1716110c2208e67180a3024129826f21d20292022c17f21c24cc4708940102fe159401c80492662398c2cc8217006601fc3be87ff181230147288b8b0efe1eac3bc88070f021f3428885610aca187413780451c860604371846907a90116019807f0efa1ffc6048c051716110422187790fca201c3c087c30f9a15842b685650c3a0c8c052824b171204dc02289ab23e502962ef93991f760892022c03300fe1df43ff8c09180a2e2c22087790fca201c3c087c30ac215b42b2855d0c3a04dc02289ab1cc1011609b8c0b1812301c602815d02be37ec2cd82dd055a07740d491e3234209340ec8045014a033422980b6a8034cc4732418182160e5c0c090e8a71f01247ce53798a6a1b0a9b7c53f21454d0e024915723094cc69cb817ea5d7147c361528d8bb6403a3f0ce6127aa37ea369c11b28010cf61bd833d0da51b2e288919910ce1f3412988410d9609e4995926509121f8293bc11b09324f9a92bd1051c45469e91590e0a12703fc84991a6a4ab0f1c0d9802ca45715bc2b28f38a3e703fc730815d1bf547b609584d88bc317842458790a34f03fc8d351df806647aa8acc32904f541ee17982da9fc31ffc14c4fbba6c61b1c9b74f9d80723f827adc5270d851e6e01d92ea843b493c0fa928082ff1e6c10e817f23da37ec007c00f26851e6e8f680370f352d46370826e8f3705fc8f6821d20f648ac5a8879b22ca3eea64ad1f30ff51e6e0bf91ed245641ec10e92eb1c8632543cd8f5b1ec632ce221848702121bac948882b097d1e6e64a821d02fe47b49758e4316a248ac83d8cb3090e04243cd4cb39f46176c185825324aa1f0c80a87bd0f262154431847f091a09bc3138f9d0dce1c4420b8cb31f4932568f6916516a348ac0bf91ed20f6087464a8b511f77477c2438fba96a308740bf91ed245632540aa80530832054402490c9049645641208b510111456620c90c9049601240298123010e2d464c68c0b0c662d4264ac17f23da08748ac821d02fe47b49758e43245641ec72f84870dd6325291dc48d284d4566029841902aa01248759157031a021c4c68c0b22b148ae10e8e64a3ef14fc2498864a3db087466f51df9e6a3e8ca098f5a8f371e6c7214fbb9c4647dc7334c95a476399a487c30b24a9055e0ab8c97192a243a763c5db0c4932ce2a0850e801f003c009814b022e4de261bc5df217917fe804856f0bfd0d5e2ef93d4843b05fc1ab821d006e4d0c61b85290f82461c65984871bfd30de01b93431fda30dc8ed881b24ee37f261bcfed230e39aa10ec21d006e4d0c7f68c368eaf00d43ab4c37a30e30dc7638519083a20649e98e7e9d8f3b1c7e684870a523b062f1928c986f3eec7e38ec1091a178c91591da843b30dc10e50a5a862476a656d1db244645e261cc529214a44aa61bc05324ae012401b8fed22ca4cc40a88c390f82477c61b8633195a30d261bccad186d477e61c8fed24ce092c998944f195b123428f8cb29873495c0298049230e00dc7f69267049645940a88cad026e4cc48f6938f0c66263461c830d090e03f48ef538f9f9230ea8f6d25700a601248c380371fda499c125916502a232b4998944d1f93121c2948cb3a3da1072656ccab19525114319cfdf1dfa01a210ec0371fda499c8b2813702a2307c10e8cad0a32107440c87e5271e114422780490832396431983e0843b01248c3805324ae32cc7ef82db21d601a47a381fb043a4a6c7e44cad8092014c92b8cad1fbe0b6c87580691e8607ec10e929b1f814bae11b92eaa8a31acc357850c8bff1bac2ff544f9a163afaa26cd0b1d8951166858fb8a857094c2f181ab22354fee20983dd10ea16740aa815127f33bf47ef807086af0d5c66c52bba24e12ac1375277891a449a3e0c4430a52476c40d87c1250d47b6893881a9787052c93b435782fe461c673835715024fec6714729903a476a1abc35719ce05fc8c380490072455c87580cf174e111c394821700da0f8c23091ed230a411c5e193db176e11444c151ed99c6476c40d8ce90bb64a1c670435799ce05fc8c3804906ae47b420c902504962a043ff881d23b6504468d51eda57617b68f691da86af339c0bf90eb06ae1ca45d180390092085c0369187174e033c8ab8077230a4fe4841809907ea09142f68fdf0da21ad48b794258d3e0ada2f6c3f706fa0e0c2f68515033610749f394248bdb068c2f69122a80f14d46af45ed87ee0fac8a885ed09a94fe60249157121e06540c6910d048a1ad2886d151056e1a6c26c4729974e2e8c9fc43579746501c01c817f0092085c093918721d62e9c067915719ce01dc8c28729210602641fa83f728563f7c36881b106ae150c3294357a21a0d5c34e8435089150ae1d183830346) (ReplayFast.packedGroup 6 0x508e2218e5ea65f4cbc9f9c2a926d700cc70b87d11cc94cbe9f982a9006601ec732926b1cde1b0c5c5932f0a6a10fc72c8e8107c64d64958936aa45748ac7e754019c96044473753f3855235fa7fac2331fe91c3e38780f4a297149436150b7806604448a586e9216d2e5e3898b96a71b100426e532f8066500288cc5e3223148d624d8512a1eb0f8c1ed50eb8e06102430d50e18cd2111285ec81920fd3fd638192cc86df05048f842a99fea0aa4109803306de4d949cb83a91c86020c3c085111cce30a43268e68a15b30a442b907e8d2f042c6b943a9a7e6390a12ec25d28610e0e731920d1ccd0aa62f98213070608ac85682a907520f948d84383a1c2495c154d0ad26ca00cc9cb8383215a0aa4115864d043600e4a2691b7272e1a5c024821300f6083c0ed809d22de034c0d982b105b202ec8fd809b0a960fac1fb90bd06b20d04866908f025942f607a9235136132ae6fd8b911cc10aa69cb8697064600cc65583cd100a42cc04180ff0552388a809d3651c591a5e1098e110bbe00cc34b855d21791a5e8568697042608ac8db803904360124019820f03b6034c0d480bb013602641f583f70496478c80a90f510aa2d4480950ad86de3fd67fa90df1cc53fd696290ea86df43ac1b792c50bbe44649c647d180fe1ec63bd90ac86df43ac019807f0ef6206c6bb90950c9a360a154c3cd10061f0c3d894110bbe06ac0df8ff5038249b434382e105521b1c1b787d10fe5446601991188d2f084ca11455387ca0ea68db8875249e02ec12f80d3265e0ab41d4820f0aa615fc32e8697275a0c841af544d85360a7c0eb5445899a111aa18c26105b550b62cc8da4a8474414704507b853641eaa0bc0fd01f14f76115812122de40aa9c6c6431ccd48d607f8dfaa457201c3bc50eba72e084c7084c37861649b400580dc86c71c4487687350e6e297a109c36321d646dc1098c37236143ae10990eaa43b04640d051a781fa1afa89ac4a5080d43ae8708033243248aa109c64d042542069e083eb2269084e10993971cd11eee3dd91a4a077495ca164ca980924f7c9b2841327d2493c9ee83dd04b619ac7ef4213a72e084c1b18c93234d325ea118802992746c48758c3787ca033c05b4c298dce21125c8c48d223525a6115820e91ff3b1c256c8672439084e109836326ca12b49bf8e66895b1b9401985db108a25a442a88590f221ffc25683ca90b71c4c5c8441b8ade3fd2109c643006630dca0b821306c6157402491b121d600e49ef80cf1efe16fc20d910b185218ca20dc363282e43ac02482130066176c654885b0836264404c8e4302964e3220dc5db042600e47bf80cf00924f7c125828104b60a1c47f91070c66218c20d8c9290b70d8c10980391efe01249ef9187192e216c7ef825b132132a61b194170426012465485db06c64f1c40d882110320e7c43393d5108a441c373824b132202640a58df89953505c1b1908110b70d8c02493df2362461c10985bf11fe432404c903b07d60fdc0ca818d195248d442d48ff80924f7c01c828104b602749f88fdf0cb623fa840c5db00924f7c8c38213075a08ac4c8824b04b632a420d908093230eb44c8538da71a37eaa0bc64306c6461ca0b8e2d20121ffc40e943120121ffc40e93c71ccd50c683f8faaa82f0d8c8c38033285a15bc7139417278e388aa0bc713006650b42b785db06c6012440d882110321dec1cf87fd0fbe219c9ea8083108a0f2c23f862701fa1b8421f824b219202641f5814b09ba3a3a655c56f272e388a654ccab19523f7a2ebc5870bad4f3e00e801500d512fe34f88fe87d30fa480684bea6b3084c01c86ca87bf013c1ef4363a1be0d8c95a519da33a11641f052e18bb617da832d0651cd9495e2b785651c5148f609b80dca2e7505c210513985360a741ae4bd7822239ca1b1c36324ad284e2b78c3690b700cc2ed85fb12d2216407e87ff227248f220dc39f0f7a17ec11286e106122bd21b1c03324324b84734803900664864321821306c6106c72183ad04560a441258e670bb650b42ae81db03522f5c2fd86e51cbd106e01992190c86106c2cd89aa883717847d14363842600e436580332432190c2f9885b06c60e0e2ae942d1ccd0d8e11583ad0522049c01c935726b202749f881b303620ac413882d307120e0c88081a306c614fc267841b1425216e10980390d964f3c32180332432390c373885b100614444228e6690b700cc90c8e430dce0f341e5855d1cce39446058c070bb6010c2fd938d10aa216c6fd8807102a21f47e791c908ce39843a3853f071e45caa00c07f00861de43618b8b100e47229e7d3cf04364b84a008d73075a08ac148864304964b84a1887ff103a360c83f8d76a86308ac01983cd0aba360c6bb8d8126ae176c83f81a91036509e3de8222a803360c6bb86e70a6a107440d839f04dd495e9cb9256a79f4b8401993cf1b4e15bca1686431bb14f3e9bc91051b654e36373810512d14d3e40d839f10894cc63ff881d20fd4c464b68fdea5c319340199161256b00cc90c8e62a41b1594a165205a20a38a28b9c2110072046c0d3938d01a23f7c8869172a3e747cc0d3511184ba44428f9c0bb0345468619989f4a2c3177c84b511984b221ce439807ea11f128407d4fbb80fe1e043bc87c30f0a2e2279cc6c922311d2e3a584209713483404949aba72e)))) (q (q (q (ReplayFast.packedGroup 6 0x46c41f2820f249d175e0318cd68b4b0a6467242af856601c20c0c523237d0366140809c80c7018c15781810bae0aa4019936528a60f2c40187c31cfe03641f28875249e054412580b7234a38aa06cc21b00660aa403182af28a60f2c3ff881d0cce03f473281810b4a0eb402493df20fe036471591b700722644115864d019e096c89c8cb90c65036601982a900c60abca2983cb0ff606042f1879108fe200c3e1866701fa06ac536830901b24f9c70140638302169409383ad055e01249ef91870bae0aa49b2806307ca4fa42098875249e4f040a8824b04b602dc3008b971fbe1f8473f4063855e0aa49b2870100c639fa380c2af25b10ece065847880c716940c083ad0436049c157804927be0aa40318701236e00e44c8822b019e096c89c880480c706042d283ad055e01249ef85d70552052c1d98bc32836026403182a104b6201661186328e030abc15480330c9a380c380881b20fe3a023f0c2a90066069c28a8e03209a1c063bd80831c5606ac9f0466b82a202da2d2c2a9055e1694a0086678066020ca29908a8b4b060484082af05524d9473f82a9055e00cc0248e031c96041418592f907aa020c005824b0ef202647ee923c8767052c90e42af8302175c32483e510ea054405b924f0496052c8c39365055e388c73381ab0bc632aa157c1810bae19241f293e908264d94024918710ea054430093eb076601dc9ef83c3249e096c301814b00661694325866704664fa420993eb07660f0c03b92e50a8a1c0c57a93ed06420abc337866d22ed199e80e81a7124a469a300c6770cd62a4a2d2c87502a202dc927824b0296461c01993650b4a180401983d51bea1eec700460380c64c42300c3d51c09169670f8df91c8e39340d585e317210ea682a8105022237f20c0c18127e5083e1088649007251348db825f04b601249b2807707ca4fa4209887501760b6c17b809d1fa2182c30083e117f64fbc21b845c80fb00cc3bd87fd00fa0f341e580fd259906063f085d703020ea4024841701360574117807b041e416ca2d43a98302084401c8667236e1f842eb822f0c92513412f825b00f60f945488603026a20144d841818302012420b809b02ba1f8433385a500f6416c0958281136106061d482330c921f84333825f04b6092c2eb93650c96152c0c087011f7e27fa1d4c7e10cce092c9b292c50751169611985a500f640fc09689b08e0300cca2e8700841f105c0288649236e4d941f280d3041e180430593ee95234fa443a80bb02ce306c16d47e18bae2a4403287e09523175c0248adf236e00e4117944d170619245fb8a9116fa0f9420988752796306e10782ad05fa18249d64a9180f64f8c09a8447152106061f2854b03012e0e56f8649081208bc8db85d700ee2e0c20b805109262fee1f280d307860bdc203860101392e0e56f8649236e199c12f85d70c0701dc1f283c3082621d405d81670c9612642a5860296fb01ec223903f025a2a461268a908b4b012420b809b0cce096c2eb936500ee10242498703219a13f432483e507860f842d2840696f7124c204853d1fc92b7e33393650c92400a0c0c875082610243818181219a059c20082c5059a43ac7e893b08c07102420386032199201608693e48fc3086c1f24667a49e175c1f28049204a105c3248f5a8baf175c4028667050a07ec8d887e115be47e497e4adfa5362fea3f0cc1718364bf2333c5d7100a32a402493df23624d9403887e104b616a4333804927be096c60b9064955b03ec07a811906351f8640291870bae32a403880cf08c20124036801500264f7c8d89365204a02641f583f7032606540c68291155a1f840fc86678cce3f7c331867514fa2b7a3f0d3010b4619cc32f8a7d0892135c3f08b7b0ad64dfc7124b7b96f62df42358b82955b033c2308c17155a419660d8fde955b0aa40fc85a30ce6197c53e8449155a135c73d823320c947e694d8bf88ccf196c33386ad15bd2016402828113f5400e70a8e0904960a6440187c3234a38621d4c03307511eee3dd829895bf161456f4b979f663cec3dd8b96900b201496285d72362400c0fd8e1525363822801d0030092026492785d726ca01c405d80d305860bf418285a90522183456f8e14900b175c8d891f903f620128fcc049204a105c1fb85d723624d9403680130fc1400e0249025082e3d6e1548f5a900b388c8fc900283031c0c0c047e18066398c7118e67053206ac2f188030ff620143f087c3216629b40418309282d3f9637b90cc972f3cec14c8fae8baf46c41548049043601c47f293df172e096c32485d7183e3f7a5cbcfe5230e4b1c10d8071019e118402493df05524d9404c864d032a1c9c3248e651cfe396473b8e8108a2147c5cb4aad955a2acc2358aae9fcb0aa4324936a87530ea4380ce230e02399a7adce651c2e3d6c73b470181063f948d246f58dea1c02a0dc1212835175e35686b10cb6199c2eb4fbf8a623efaa2ec10d1cbd410e3329042a8b704ac4d85459848e0a42620cc41021a3182070c0dd01c2002c1f38226a8af00cc90c92d890a7214c339844888fb14d423e54558a5611f2a29c4431cdd4cbe25f81d6a5b30aa473248878272221c96c52b5a65e4ad2a27c6f713d150c61e683cb259b157421f92cca65f19249974de7837a27d26e4cde70b323722368c00722f107ce36881f305b5) (ReplayFast.packedGroup 6 0xc12491c90d18690ebe5d18a13046708cc1d78bbf110f221c3d8c81912190ebe16482cd01aa058c1d747a7806e215a1d7c07502720a7c1508037114a00b401e80910f0a0c1640c890d181d0a8e3c28819215108ce16482cd01aa058c16582bf17460c141198129265208c41518bf88467248c09c89ce825b2fd443b8bfd05920b3414e829b14da2a4c06a81630f622e7c09c812d135a08cc381836506be03f41c783af17b214ec0c387a70f0a2b4a4d6cbb30616273a096c13901aa2efc081812d1359273e14e89ce8f6303fc3d88080910f1e147ee8886952729b45fa887715252b4e04a82590c7e2f52556c2c9059a0a7415080f3240e4f3254ec22f0fc12a4e5498409053a0a845d18bdb17e201e43ce849901fa03ec09b80810ef21e148f88095180609648c88c2695272e8c2818c0e94db49ec5fe4a1390762fc23f0c2110fc124be204919092470c2c600487780c62ff242bc29f05420f0c896483b823e1e7241ccaa7065a2a72414c1210f3920963439362902b14dc5194805847a44523cec49927991dde7ee914c8e53490c7ec9198872b043c1ca47018b1616c49b983e08da3455426e46338d3e19e2316c511104249fa2ebd20d251a000476b88548b4b07b4980858903b515c63a38815103d158e90f91988aa714c4375934f083913de17b910c891f1f0c8f144618dca4b821cac6eb09810e0e34d82ba85bb00148f14285800245e212dc39521dd093e2ef856725a908660188082841f430c41540df81be4602105c06905861d9209dc5e3260e469206fc8090e51036649181bd125d02fe05f8460816f215c8cc406588a204eca05848d020220e441d879710121b4406f406380ca46dc0319143108e0fac105818d20f9018e031880480cb019480980638092036403180b72286211c8db818d268102de06c8063001e00dc97b8fed230e01941078e2b1c4e37d4712923b1c3d018e06c8219236e033c05b8211007201249ef806327b2093c5d38ba31fbd093e10891b1009216fc885421980ca175a06cc06501b20864711820b8416096a10cc0d900ca086412785db04b63824714825f8a6e434a12dc20f0092450c42391b1045a102c12d884707d646dc83e80bb23d2012401b83ed045a450c9b2807702ce039c01692550b1246dc8d8820f00920f943b283e105ee29fc92c86610afd093e06c8065041e01247158e171846307c42391b7042208b41f5840b20fa39bc05d85312212108c17b881b013a514c3fe824e84b74f0c2a9812e84330194024820b0432382429b841d103620643cb87bd04b6389c20b93c320fa37d409b90f31c4a49e470f8101186d096e2ed87c127aa38949798df481bb1e7406e4219841601941078e2a8417086c8638037009201a442383eb20fa1d9417b822d224503660318cdf0e02018c1058cd50a6e107440d839f01b24a3467240d984961074410886700c62e9c5d1806519ae46dc10891b10bb6086467191fb05ee171c06c4219a20e1934675420b8416018c0249025082e33546718dad10321f9416e8049204a105c6718cd50a4e493c66e8099026e114427b864d0e2633aa105c06500c600e466b4065841e4d9401a8065142639fa032c6670706012412f93df0b4a00dc03b820b04b608641e193e900ca32a43018068843300dc024828527b1082e2d2825f00924f7c01b820f249e02649ec81510432082c18243838b4a097c01b804927be083c10d806901a2033c86a825b060b308c60f82da84bf175412f820f26ca39fa12fc25f060a492c01a93650705014620b8050860b097c1078e65041e39eca1c8e1685bb012492788290131097e333820f14da092c12f8e650b4a00dc024821b00d216ac107862d082e01449e180d305ba0c1470b85370356178c7018c21183a4694319911b0f8615c42b184870922123c41087771cde41fc43b92791d021ae472590350a7a0c2c5ab462d8b4a00dc024821b00d2032c3658035041e39dc72c8e170a6e11442f1862d104a380c979945294db169401b8049043601a401a820f224a409404c80fd082e02ec3b282c102ce047c73b8e6f1c2e514c8a745a58b4a20169b2806319d11c06107806319cd199e01a8f7a8b4b012433393c30b49199e0318cdf041e018c67190a519cd169610780630b4a105c864824b2822339a2d2ccd30b4a176c67345a58cce1fec8048ce6841f19242d2820f24f6018c6498cd68b4b49ec031936519d2083c38085a50092052c14280988b4b1c0410d806324f6083c8c385a50ffe20743fd8a6d0bc6192c66993d5280e1072380d27b00c64d946748649041e1c04841814b230e49ec03188049523178c9ea4a6d9a92351c67985e327aa1fec14c4701a4f6018c9b28ce90092083c324806324f6461c380825b0132052c402c5a50ff6178ca21470188260124107864927b20f9403880cf01a2004c1fb93df20861c040a58aac8e03018c93d84130c92169440187c310ce1fec10783e500e2034402491870356201404c824b0bc6192c114879102e61c0406d848d15a6356c35b8d5e900b018c93d84130c9216943fd820f07ca01c4068918725a2178ca2047e180725132107c7e124f6018c10747e1a4f6018c66f80630c92192c93d85a519aa1ffc675881d21291c0667e910719ed199e9ea8ce2841f083c66b4633806a47548d2460188863382107c649045e)) (q (ReplayFast.packedGroup 6 0xe7c41f4b8384a244aca04939896fb047498a4b2f881248922abc1f10aae169a594c13923e12ab603192b494eb1d8c2e286bc8faf1cec7f742ab854e1f5c10240bd85c60aaa05dc0bb017a026a52ec92514a6297c2338a4a944b1cb451c45e986c6298a2adc5e90ab51f6e8128389013513fe01c87db00dd13e627f84f9080d288601c81db05ea1ecc88180a8941710e406180ae8f8b1a4c1a9479f8f3e1f148724a0987e20fbc1c0837b0dbd1d360ca85f300be19c4331829d05360eb43a6822b024e1c141af42a1832a108440d8819054248cc02f879d17e10a861cf877b032a0a845048a0b0ef6020407e91e09417065461a85df01024e042fd4a09a46606524f0c05508260f724d9c421103648643de898d800a3fda0cacc1f032a4e5c33a8663131a454c4f089b2825b127c09649e1846a2e8a096c29d054204b24d9c98d13662fe414d89e11bce28024d9c98d24f62eb410d803527522f224c6d031174522b6100929a912b4e5c5d1483ba45a4762045c12301151f5603b829f05420f0c98f4195983e0654017883b0fa91e7608d879c907701fc3bd881b24d641fc9758c0f18562dec60947d58faa2e8a414c5e7081249120cac05f10522f6c331867700ee01244b681950892230a26bc6630cee11220cac077009225b41fa908310ae19dc166918708c6231c1fe898d087e20ec0c6819509ae4f6a41dc469113920a660f87d510524e5c5d88233176d20a6165808f059209a4414825117f920a645688568fab017c33186771fda00dc206830520624d44043844b022e300c4148bdb0faa2ff2414c0371fda01d4024896d27b6230a412c21f00d11f563ea878722b91f563de8bf918022fc412881ab061608823e9c06300891d3614e829b075a08ac1ae4163853a0a6c118816286e728a4510832d14c105f608b830c82c70eb41ae412d829e03ea030cff704a642bc13c405f825a09cc030804500be04b40b1817d04a22e7a0bec17d17be0dcc40d877b010249f407e8aad17b90dce0be90a917bd05f6096825102c505ae40d88190ef61e1453a416380be04b4139806105960b2413489f3048a058c3e6882102d61cac21387d3064604b413989f3053a282c14d8a09057e14c4293817d141a0d440988a191436209494a837282fb1f4c3e387850f921dec02f817d02f2020404a8b9e82d7058c3e987c90ef604b413982cb059209a415f83bf141a05ac3a647d38f8e1e143e4877b00be2ea453a8bde82d7017c096839d02fa02045ec4163825a09cc02f82cb059209a403089f3048a0b3413d827903f605ac3a687d3273214c441d8caf1052058a3e9c12d04e6018432b805f05960b2413489f304860a7c14d8ba918a62f7c62a85df0e7e21cc50b802f0b8a07723a6c061025a1d341ce8c530e2a2f7a3a6c061025a32dc5f68715a6fa108a0b5c12d04e6018402f82cb059209a414d8a0913e60914191824303724cac13d874d0c3a0a745058369115a1cac3e9816b142a1d443b0875b1436285c50c86c50e2a4d2c3ea88948fa72f7c952803910ae311a0b5c72b0c3a04b414e8a0b04f60da419189f30536282416482cd02fa14c441d89b302d60d6c38c8a1914361a1c94b474d8ca2194c2d5872b20b2285c3aa874d0ec2286450d8a150d0e1f4c153483b84f605e44e646f984720d7a030c783107628945fa812d04e602049218a5d01fa03fc41486f9047230b202dc06100b600b252ec83b144a29740964a6d8b4e18e252ec2730102490c07e8c4104721be251ac443283928960968bf518020e5c1398a2505920afc1db861113592896600812d17ea09cc16482bf076e0e5c4fc483b80be2e8a30bc2390af243fa02fc305025a09cc02f86171076311c1198bde9077017c41d903117f120ee096827300be185c182803705920afc51a8789076e289413982cb059209a414e8c8d17ca31dc128937d16522434618883b1905289614f829b144a2fac5f18421103620841cf87cd1fd609f42ae8b2e946b319c5098be08f1300dc33a8663053e0a6c11b81df03ae085c2bf4617806e01d415f829d053601244c6896d061a02241fa88b7116641f452e88bb064a0114818935118ad017e182803700ea04b413982c9057e19dc166829d053629b401a805f009225b49a888b711660edc45d8325188a31dc1ce8e4f08be14dc93588c7119631e4228853d18f5017e0968035060a017c6238bdf075f010c8ae87870f121e143fe880910320f2c8e4841e80bf04b413982cb059209a45368305057e2b7c1db805f04a228341cb8c7705463f8a02fc12d04e60b2415f8a6d15be0edc206803700ea0a7c14d82a117c60e5c5ab88bb135a28c4016861700be0ebc51a4b57806e022256fc03726a12b4e1cb88ba94db0c145364a93808644ca536c12d04e601149258c53191a2fac512c2a322b9287e12894108df30b2415f829d05360d741b286f9077d284e9be842093cb09cc02249e39fb642d24d6c29d0536248e50f8a25065a28e243bd21321d11e9e134825113c50ebe4f281bd143d08ce12892a4825b2ff443b8bf5025a08ca182c0750f4d08ce5ed94570cea198c1198ba300ea0ebc182803710ae273c491803d008625b46468c5b0b0e5082491c785012204dc8cd89cf135a30f4491881b0ffa402461649cf845a1f824d6c29d054203ec23f849f0f22177c6584305875e) (ReplayFast.packedGroup 6 0x277457186a1111a0bdc14d88c101a60e8c8708fde918300e44604ab780760212259c5df170512c625984b0956733540818cd2956300dc04249dd91fa2772544c37f06fa02624eeca79011a0d244ee4a87842221ea53cc695011a0bdc1a983b101a527764ff8a0308e227f24dec499092a02ba446c8fd111924c61f9840309b92236046834b069a1364571834900722234460c2091f9d2236046834b069a0cec14d8fd92412064c1d18fdf07621b4c3f6d4510fd921ee01c90e300d91fb635686b309ca30ec65a887b0fd9222e76b8f14910b39cc0838cea90f721ec44280d713821ce44e34885945e1ce4514487b93ae1ce44ee47ed938a28b406b89da880b0fcc202861a8fcf0fe427393bd0a1d1d4e0199004813f067c3b383be811b027c046820905651a163a788d108e22302046d06d0119196e23888d2811b0bdc8c6808d0d0a3d6c51682f70cb6027c16783b7033e3d6c2388a288d0b023417b865b013e0b3c1db819f137a0ee439581930ea612dc342832f0d8e2a24445888510f61f9c15b869f06221fb42388ac126c22b5a3f6c65b05ee027c16783b70326276a188c37106211d4e17b865b013e0b3c1db819f14c224c4046d15114a20bdc32d809f059e0edc0cc819f22a2136452589bd05ee196c04f82cf07721cac1db81931eb6454425a808d15aa2d541b880d7065e1b1c3f987ed111a0adc33d8a88811b26f425a82f70cb6027c16783b90e560edc0c9819f05ae3d6c8a8829b0cfa2a1c55985b3156e0cbc71782011e56440c01c82b71562198434f8a790ea6023255bd15105ee50945a94ab38e5612d433e935f10f220dc5138a89865e4d8a543cabf15b60dc406b832f0d8e2b249b149bda612196c04f82f7059e0edc0cc819f22a223d64de89c091e723cc47a802c950b2a145448ab8950b2acc54285ad150d2ace2d885b3156d02660248098937b2acc4de4fd1938e272439689c4813f027c32d91511fa20ef40cf8199137a45c495c4ab388e22712541ca8315653f4617b829b1fa20b4c1d380d296ff147428c8ede96f3067c8b5409f85ee3f6c04f44b396f212cc25b8b7e96f32dcc25a8b789f77146438a4a5984a25012046c0fd09ee0acc92f84e717ae0ea404681c7005a0fd41fe850e813f03f47e8837f20063f6432d8f5b22a20bdc15b906d09ee198476b809f24be29fc2728e6a813f03f427b8ab105662f5c1d491930076021c04283eb07da071c04f802d007a296276bc0fd1f763b5a52cc4e71c6a37f47358d791cde123489449df9c8604246fd49d59d7e1adc761493188e229a2273c3eb07de143a272c93109ce277c27289d489d3393c72385251c85139e27384e914b13f4617b8fd0a0070bdc1be8fd19fa241ea5ebc2f717ad23f617b8fda91ef23dc47e48fb80b2104485548f791ee11c447d4fef8816211a7f2c063155a332a7edc19f01a53f3e0d881da87530ea47e78cda956301e403a8fcf075234ca557c3f127192aae7428e429263298c52984ef13ad12c65558ab509622aba32dc2f7284a196a0b4c16912612a0e54185b115613f66357838120f5196e17b82b70cb60a341599357036241ec1d280d29fa3196c15b4fcf8752334c0848ce097af0adc33080ae96332f5c6754abb8b662c62544cabb0b5e2a227ddc4b7096a292a7cec467118d0c6e1bd831a9ef711944634f5b85ee0dec15b865d06353c5676b89c1096226f276bc9c714a212cc5304ec98842488c43e4e838e92476a740c487213a146488f4de78bde101a6c9c001182533de3c28791012211fc9454cb9808649023d8c13901221e143d84cb782824792429c4190092014c035806d0fb602ec99b42a98552336a390c5c710a51b5636a8720996301dc20c9006995f14c4910890c99573f3c8a49008812f025c7ed82209527178c5494b6d806a49c25a3cb47064a2db227ec4fd238519b6339866d0949130622192c90981106e01a841a8ab300ac0db86730cda156489a4ca9828204e47624a9384b22a4a64ece831b25324e727830b1d9132360de8e28972b47c4916841e971f054c0ac87b2963b052c8414b1381fe2c4a58ac00123d52c4e444877924f902de05b84228e5315bc3944ac9971e1fca3ebc5b3037a1f5a340c68120f22e52563c4e112492b165628b13158e13bc58e4ac5962a2b142728ac8962b139c2748b1498f7010c609d19b245a36b25f5c735182529d62048bea92cb05b44b243a18a623c521b4c369074121c63ea88708ab715dc2ad468d85fe29d20b1c12302c502f634680bc97eb042c5fa4c7982b247da061c0c3235d31de0ca8c9c8b6b16ac2da4c679efe402a62ac40123a5314e317850883d704e42968443090e436c93781eb1055311e0be814f022e127c1f591a324bd31162738e4684c309841d2829098830004187495d809225748c24c3d809e3e722cfd0310fa5156e0d9859f0ab530d612a9248986309544d24c2da3d600049244c2b8dca1bac7274c23a10a21f2610c63707161c8a60fc2e10555006e009801b00d9005600e801500d930763ed826a98370df41c481a498271cb43998b6c85070a0c17d935498074a642b2856b1a3d2fee206817c97ef147c20f92231f9d2fae37b918297c709447dd4be19fb608a25efc53725dd2f7611e8aec97ab1e147fe4ba980924f0a5cbc7cd04f52e4621f8b2e907f14c4486881b105a))) (q (q (ReplayFast.packedGroup 6 0x220c13d87370845166e95b80d28b0f177c87b4581931a01fa267c033020e121c93744c5899e13122b3c2ff0d79135e1c090f887130e24a1e44a9893a142220dc34b27550fce34a916c81d303a418c43b5a56e006a1b6c21b0d950d7622883e70a3e0d7441e84f10c3e476c91183d286bb207c8ed4305860a013402593f8860b01ac036820d1fbd0b2e26584448543178c40b429d8bb6205a0e0c1ab0ade177c804841b0382200c1969394850309643dd42718ade2932096cbbd060a31f2092c12500c604b20eac19518f9058e2d78c8c825b058c1ae81250ce2198c14e829b17ce07545de8305139e49ec63e8c5d18ee04b4140828d0462390c12c813b0b1a32643268ca50e0e1b9c150412d824a058c0ea8bbd24f631dc4e78c5d17ce0d7409686750cc60b2c16485870ade09c412c8aea83ab058c5f3835d024a09640ea8c5d222e1f0c3c0924283ab178c54e82110fc231dc0ea822b0aba390c2fc885510be40548598223044a0014185859b010630cc648879d17e90a865998b27064a2caa0b1c89500be04940ca835d02c6273c150864d0cce31a48568c5685430c1460b81950aca466442a8859100e1ffc150930f2012316a1aec12d184d0cde50a8a170e66286a16ec5db0bf2215442f878521663ff4000807e8543175c5f2428b84aa4c6a122c5f30089087e2ed8855101e076442f87cf0f0a09544418ffd012a09ec995836d252213b436086c925b5075601c8f7e824b301c5fe812d00be06542f9865303aa4abc3ce821f024a30045f88ba30f0629da10fc05f025a06542f9865317fa0754957805f032a17cc6138c010bb6087c2fd86e1066e3fb4122421f80be1e745f8885f216629dc7f68ba283ab065402f8c27181e176c10f828b17460ed460081d50dc2211442a885f0a2242cc4109291010212a4211428b832a017c14e829b051630041d881d506ba1b8411b884517f2215480a9322851706542ed8c0f21ee21540ca90f325222fc423f93cc843f0654607805f043e2e8c08b812317e232cc600421f81fa02043bd881b24fd075614e829b07620d820e4c2e50d0104b60e482a103aa1db409681c90eda31dc33a81d505960a8418285a70cc60afc6378c990c8a273c35e858118ba159c10f412d98ee017c7f6828b139e1e6c6398c6b0bbe1bac096428b98ee13ac145429f8aca3472145c5d51c51087e5328a0114ce0a2c2d8870483930a8418281d505ba023c10f85f3032a326463e81c9053e010c98d421f806e01d410f8251011e09cc16582c904d227cc1f9869f04810fce457931b007a25b210fcc770f12087c1f98201142631721f9cc99249638a210fc273057e0b2c10f808f05921e9a16ec2a103aa0b74139803700ea0b2c15f8be7193201243e9896d20620a7c10f88a685bb06542f987d317b50a863a68bdb03aa1d3415083f304a21fb464c84d718fa010c8ae931b0f0e0a7c3bd87bd18ee0b7403f44d7854207543a683f30fda0b2c164827304d2135a3f6c251032a177c5f1800500023fec11144d79932094414e89a518ba00e442b8079124224dc619830b1c8608e43f68c7687e72ef45cf8a1303290a863b681d517fa19141508c7707e62ef2150cc770bbe075415f86630c8a1af463b82a11932486c26b8c5c8fdb15947f5885510be1e148598c4100fd1d363a687d30edb17cc31f819518dd1d364f285f3032a301a392c7bd22610a7e2f98195053e0a6c0fd820118ba00e482e81d68e0b27bc4f685ad13d51a7e0fd90a089af329463b86710cc60a7414d87e104560a343838e430dce1adc5a48b5b064a2dc21f9c5df17922f6429a824f083a2eb440d874d073e4d245d943498c76190c02241d58c7631dc320864303aa00e410b8f7f0b8e0d249c78039042e3dfc2ae83f309ae2ef45f3868580662f8a26bd39708424df45cf43f397624e8c63743498ce2198c3c48707057e0b241dc834900be31bc65283f31c850d267f684d727b628f20eac6410c76190c0ea87d3069110d60918240825b17ec42a93670f2231d4243812d185d0d2663b83491c7e31bc02f8fed086a31ca1a4c599069111c65118325145d0fce1cc89ac869331dc16582c904d20d2402f8fed07e62fb45f484358bbe30e21f9c6710cc6017c7f6870507e6323c1288c830dca28621f9c3f30e2a31a42978c60869331f421a8c5c83ab166431d86430692075221ac3f317cd0d2621a8783069110e629a8e3e886b31dc5d88bb7175a1f4c5cf83f384a2278c8ae4349a4862fe20eacc7718de31740229411039309445f341938a0e0e3406387250cde118a046ca5f14c21cb4531401b91fa0d24046834b06760d3417b920903260e8c1d890410eda07540e483f300ba006a1f9c4d90d3e11241e28495086a136c1f991aa8393111c046834914f223f490483b105ee41040e481d50d0a1db41d1819306960cec1a6888b003610e447a401b853601b400d804d220603cc7ec87ec8873017423889d31186293c5258a2701ae171c016846b13aa10e4524447188e2297c3a78a2913ae119c2e380d714a610e44ea447188ca11c44698a57005a282c21cc43924be29fa342c0210032111c3424abf9dc62dfc77043cf806642241e74ab980c62a241df46df8dbe42fa167c2cf043d161e8a9858695670df414383be93bb0e04392488da07e2acc67046d78dae40021a4c08d0692) (ReplayFast.packedGroup 6 0x22ea0a3c163028e22ea089c163120a253436388f112d60c4406b87eb0f46044c25384b7088e25620a3c17511a61ce4058802b002e007c014874f02ea1ce417080fd02da0ff40148197033e03d445288db113a051c15588b6828f02cc1c082950d8e0cbc1b88311028e1fa427082ef22262e1431b88cf03d222ba170c2e9033a2282169c37b05e60cec1dc42ab8702418a153d1bb062102c605888d7122e05d2101c3ff07fa0b4c1bd86de817b0f1443040b184ea05dc4c0857f12ee09d40bb80b102f625c2058c1750e5e09d417f86a7078a0f0c4ba90230b5616f42e889791232079c8b8894305260b840de820312e6117c9a284fd0162238c48380bd06f23fa2101c1bd05c2079c0ba872f12ea1a0c362842b05561dd43dc8469054e080c471832304e62de2155c54f0d4e214432c878905260a5449d8943129e0a1c19d935484eb058c49c895682c705d40b187110e62268c49c898082c70e3c0ba8a17134e058c4cf8449132e09d42d585ad12fa134213aca17134e05d40b1898f071e267c1758449132e11dc3498987078a0f0c15586370b8a217c42887b908ce0f944c285d310c21ac44a481bd04e90aae50b89a702ea058c4c7838f133e0bac224899708ee1a4c4c383c507860e1c4a8846707ca26142df85d310c2134435882ab1291171630e86370c5e217c26881e90ff111260ba838f02c611dc1e1836a82c7285c0b189810b9627aa0bdc3c50891058e50b81630b9e26020b1ca17134e17144cd886d130205ec4a489970056005c48f81dd02c517162de897c855716bc0f38325055515fe2bf83030b8a207a2bfc60d0afd285e5118a1702e9112e350844a9347268c39d8735134d28a635786cd024a42fa513d387120515fe1e386910b8a15fa511c939117d25de4bb89398786173c1f24693878a0f0c49c44458d261112224c69308910df61f6801713e6022414683bc84d30df4134497d878e0f0c4be49938b9e22fa4c7c98f133e1cfc4c942cb8d320b2a4d1c9a30e62267a50cc5d3117d285e39d88d293cb119c4ac498f8e761cf44c7499988ce256a4bec62f0b45258e161902c927313ec22d491d8d5e1b3485f49178e5a234a42fc85f12711ac6358891e903f0f1c015801724c61a442c244d189a2266a358c9170e762472268c9990e76258a23bc95712fa1cec4c0441b80660eee128917c8707225c851435b878a0f0c469847708d6227495f88c685d300ac00b801f00521d3a15dc3fd07ea4d1428941759cd24e5c67581751cd10ad61f68017011109fe35082ba82eb0d6c71f8017239a0d6c71f83ed108e0d6c71f827f13ca0fb400b8089010e08c4727817501d20ad445b88bb08360eec45991dd065a1c2c46b4175914a27941ad8e3f0d620fb400b80890462393c0438383117605d4174889d056622ca1c1c3ed002e0a3404442e9914a00ac00b801f005205e4199874f09a2235a15ac3ed002e021c07488b706520c9446b88b30e160ad408f82e884ff0fb400b801f07ea026c8128089010e211c13f881f046222ec45b8e4f06520c9446b838311651ac64f28f1b13ca0d6c71f83ed0842206c3fe9009108e3b6a1adc9e506b6386a16bc6b105a60b5c3578a7a86b7285c727835b117627ce1f6801701120d3c043435b93e609cc32b8a171c9e0fb400b8089010e4c5c45f835b06aa4c342e985cf11ae22cc46688a70fae234a50bc27313ca0c8c50b49f393ca09cc50c89f2943710fc28a87569433005c9a84a17877a2b4a4f9c3bd15a6393a4f2c01713e641bc4f249f393e633aa50ac1fb019601a24f9c9ed117e27cc2e788d293e727b44f983c507864afc4638467171527ce00b801f264927b645f83c307c927ae00b801f2669279622388c3088639ca267c443099d196e32d874e92d723c44a6832f12d5278e20b8077093a379a0e9c1c703a600b24eac04f21e9273e12c8094935b1d346ab4839907226361928333154125b603c8499125d10f6223843c927f04640a7925e927b148c03249378606498a490d31d1ffd23f62bc8ce491eb1d642b34895893a16da145c28b04aa000480d43bb85d20eea147c2fb051e04c2445c72d0d8a4942439ca131b350b0677085291dbd0afe16082c3057e0b1c162916290bf24fc39d893c815301e402580a890b31a7481c484586f60ee240fc34501d10a2617d82890771205e0cc90ba876f0bec14483b68d1b1a44346414781ae051a376c2e30dd91a2e25b8dfc85571a2c0de82aa8b4f00d43a5436b8b8e0f92173c2e927ed081e2ab85a7078e00b20f2c36b03ca0b9c10347ed873246ca3f0c03522c11e9e0a092148f4b1e9c3d247bb8a864d3230acb9b173a1cec5b746078c0e185420347a78f4e2c043968afe8f4f1cd43988b208f4b2c94581873b16451e7617982fb03b917de1f385f68a0b1414965478983d218843fc414786e21fcc0a387a50fd509d60f28275040518a61cc827a89e31c4c883862907ce162c278844f07bd0d86240923086430c841b04783800244ea3b6c49f01e91d3612c91ca8e0f08445438015265e01c2382c5db04b221cc00280011ff6478a373c70b18562e4a037c04f07c601ba364c25923a11a7e98e91f08d03110c508407d80fa206a33ac7db02cd187e1288d0a80b301642d083dc8baf435c20e45d58b1a04ee129813a843f095442a885f0a22087c40787cf1042)) (q (ReplayFast.packedGroup 6 0x449c40385f90bf6403c941887d0ac215b43fc86e3085d0dae98e91d885e700d41d740e5861612340a291890f0e1e5c3de82f301c9050e2f18255121e1f0c80a87bd0f1a1e4c3e3886323ca3ff48c4849104f64cac31381430d820e6496d433f87322bf2188c311067e09121b2ca131ded0d6e8b3881886a710841a8c81b10321ef43c291b91ff90cfe8ae8785103249fa122c2451ad90cc629485d686571ba429784bd083d0c461228d9714263c2217ed339090e002c88d42f984a245743c387970f7a4534179c00b04410916031824485d718b42c34245848a0bac0228167802e4bcc20c91e9009200dc8b2805300ea40c44148167058a02ec31d882485d700dc175935100890bae12282eb008a0bbe00b9165081a32c4075830c85d70bac206804485d704bc18642e18dba0c7a122c24505c10ba6221852924dd0b86170859f08160c3409492f31be6386470593b92646243c76642e18b3e0b841748e0b0bc610849c2881b0f7a45d499184871daa2ea46f942e99dc20b8c76942e185c2512478542e590361ef499142e3a7724c8a150c5e3090e0c2c3cf82a085c33b648188f18859f08c457642cd892644f2165c63d1c7d0b2684f839920cd0af60d981de85771cc439a8a68857348b465b41f7865a0cac4e341f1802e07c40fb802c856b005c1c581f285670cfc8a842aba59e4aaa153c14101290a6e2218e248527107c91183d6851b10843c1874a840700d466b41eb907649fa0e7ce430d86336a0e4cdf71c5e042471a41bd9c3a387c1cb8e0882eb3acc721409f823a2012015c2fb076e073c167402984aa00cc8be401fa3ea40bc9fe40179446007c00b88be803f06f4014401787860f9400b801f264a4d140154029805205d404f875503d500ae4698f9d118500a601481c9117600ac46541c9813e1a3c46580291176027c39b8a2911b500ae39f88d28053027c3ae809f024a00a434c891d11b6072401588ca837b027c1e282ca8057027c1e282cb0053230c0158017003e00a40de82030e9e027c36686af078e0f1409286790d1e0d6a0dec8db037a072446582039446234c04f847511562274146835116f107260ba809f0e66234c4c98146837b027c0158017003e00a43af87590cb5027e46b809f0406005c00f806900da4d1414d81c90ec21d8c14985cf05f229f433d82ab1ef6246c4c5894712be079c2d781bd054d0aae1018017003e01a403681c90b9e4cf446142a78666307a0e4c1c911a50a6e1018017003e01b446783c30b7e0f920e4c1c9040600ac0148017003e1d3c034934508d6231a0e4c203002e007c04f806d07861d9c1b583e50b5616fc14d88bb013e1cac46b867d26be21fc3db82ed0406005c00f8069119a233c45581c90fae499445088b303720d5415941c9866a1cac33e86b910f220dc1e2875111b6222c46181c910c222ca14dc203114d0a4e3488017003e01b403485cb14f909d61c58fde8477094c12c8db6840728644f641eb8056005c00f802906b61d3a05ec2cd0179078e198898c8327049c3dd417b8d5e1b5a0bbc40d047505be01983cc82c702e45eb41478d1e23d2089c4370a090166208805881b30a6c51040d780ba180a05ec2c5233902ce1f88c548163040c0f5409f91ae05d4089809f0056005c00f802911a61ce43a7409f817a02cc06b82fd0a9602c41468131013e0dfc15d40b1817a02cc06b82fd117e0f0c033802b07ca0df42d58ab906d602c400b81db11b60e040988643256a1c8c32e82b901b1035e05e80b3002e007c06b828f00d1036666b80d91229044e05e8177117d02f613a817502c602cc4b3873912be152c0b1817512ce1ce44af80bd12820b9414980b112de13ec280895b120a051c4a686c7065a044a0a3c0b502c6259c3528175016225bc1e383c50db226841c38c210c3a18bc42f84d106ea07a415e884f24b6119c4b0869d12b1044e0b180b112de05d44b3873912be13ec4ad8501022651144f2411382c624144b380bd12820b9434382a711e102f60b1917112ce044c4ad80bd13c9044e1e283c70162058c4b7817b134245c44b381750e72257c0a388f1078613ec0c98a7f120a044c0b788e082f7058c059917112ce05d439c895f028e0ff41f686a109ba15320a3c163016225bc0a3895912ce1a4c4cc4147878a133422540b385d6051c1fe83ed05fe080c0bd819d09ba0aac06b82b50165035e05888da81670e8c191819d005205ec0cf83fd032e03d417f86ad003e1a4c06482db03c6418c45b917100520ff407a80b3120223bc4a280d70d1502ce14a802907fa03d416482e1096e239448480b313050b866fe80d711490b2614a88e911ba23e4059c37105c602cc37686ab1fd10aae0ce8029002e0fb404383fd032e03d428a83a905c1080e0a380b107fa0f141fa83c305560b44164838106fe0dec10183a3132a254c489850f0d2a118c4a58989065a311215ac66306a50aae15a814705fe0ee417782ab13e60d3c0a3802905de00ac00b801f05d20bcc0bb88f285e712d44d58ce085df0ff41f6812709b50aae0a382ab033224b446f82ef08e624aa177c3c508890aae0588147055645c41b242ab805224d451382aa856b0eb40a382ff01620ff41f68029051a0ad4177818f126a225c07d87c509aa04ca177c3fd07da136c177889712690bbe1fe802901f20ea447642eb82c6) (q (ReplayFast.packedGroup 6 0x1a6440c88070f0a010c5948fe326164a0c0f487f91096029c0d5800c8d6318ec68f465b80ee117c3e9453d8a7a194a172c2e5022a091485488190f0a476467442e5822a32ec08a8cd719d2018c66c824505ca42a2310ca3f09f3191c2a541bb8a76149c6af411589f206ec08a44298cb645720ddc245037610a435894350c411ac60218c131c4d18860218c130c4249ec73b46218086304c85488190f0a3f8c1288e368bf31e5c3de80e08853102c0dd82450852492c29b8b9502720c3408f8df48853102c03a845f25e214dc5ca81391c0506ee12281bb085238a492b869888530914a1a842908cf018c6b7442988ce35ba0ddc429037649ec73d41bb885206ec15244298c7610a2233c63b00890bc60e08e46854b01146f541bb82ce35f208ac1bb02290a8e2fc90a8837709140dd836b0be61f4c11ad24b1add06eea1a8e2c822b13e411a8043022a39fc3648e2a827b0a8c7ff411589f208d408a813d24f600d449082450086304c01b8bdd0a6e42a4149881b104220643fe88270f0a201c1e58fe310fa10fc233862103762cbc71b41bb9c7e0e6c3a2413d924249ec70e4115a4f6091427c8e2d0086304c08a86470b4e2e447e54115806a30941228043094e00dc5ee839b0a6e2e5420f8293027204fc09e881b1032208c35486990ffa1e1440387ad07963f8c43e844103d211a423387f90316212c42887a1014e1f8c08a876b054a06ec17845f9a45a2ca2248c3bd07362d7a11ac23508531f4c6bf4235885212442fc823d046a091401a90a910361ef43fe83cb087e2cbc3588647264638e2358ce4d1cf24bcc49e8e048d4f149c3ca4699806a50da1cdc5571c7e0e6c71744918bf208d411e83bd048a12442a586991c7e38bc29d839b14651a662ab8814892308d40f78d812152206c3de93231ae107be01b807523ce105c02490c904d6432c16181ef092201a234acdbd264637b2214ce290c8e10a2302c2c303e510a612285f9046a181497984288c0b17e42058075092635bc20b860507fd17e62058b56876f2a241db44298cc6107c40d88211032208c3fe87cd0f5a1a642148f271e462a4474344298cc61a5421485f91d2d10a61ce84288d331c0c11e8bdd025200bca1844298d3210a49ea85e31e591a660d68e948d2b3d247a582532731198e29d85271e9517e67a78b311c9d13e612284f90bf2198c34a86990d4e166c02187b11c5233bc406927f1a36206420a849f18be4b3a353c66309f217e4353874d19d11a9e1b58d208d33198c27c85f9048a1a6440686a5a152354440c84150f0a201c59491f110fa33d409b844f093e074e0e985128d3313e42fc8d19135a198a34ac4f90bf23554a248d1e8cc71a5433184f90bf2091434c859b197d1a6627c87d28d2b13e42fc87d3198d198e27c85f90fa633322fcd44b048a17e433186932892010c3d88531121a206c4168df51c3a08c43458e1e8d270914348c5310e29198e331859b8ade166a345c443072919f624091268cf71f4c6d546638fa635ba32dc2510e4a1e1a316d4491c5508c6118811d156118ae1cb827d142a062a303c7d31be1180e3e98dae8bf339bc2e9d24b1c491746240920306dd172e37590868b8b3ffc12a88768b7b094c8f145018bca1f7a27cc4f90a0219247148245121a00d484c881a8b37243401a939c8b0f20ec486450189f249ec280457f907642a2280c6491aa513e627c85010c765124714450189f23384122863b2152206441187850f5a18f428044f989f215fc56f85868aff2b7c2bf45819e8a3c844908da889f3091427c85810b0f512466b45818b02512470e4581a892243440c8807103620b4298926b08860004a0e91791c5a37d47138921239e35ba27cc4f9048915fe68c8d5705c6349a27cce352152206c41087bd0f9a13e49918e7089f313e47a24557872e43ea2a7d00107fd143e8e3802c8a0b0b942114501881a3d9c7e2853b0a02377c0218c1316523ee42398ebe8a0300dc8b282ef26a204dc75f928f1ef113f65c38da289f32e1c79544d18a4e10a474743c380860f0a266c5df1fa9074e38c854d259d005e00b81d28153005c05444c5802e278a25bc0170c0d12d600b84c4818b005c06241f3802e07ca1dac0170769124600b859a80b7005c02d4477802e32c2239c017232d11ae00b84f881b3005c06c445f802e20a206bc01701ad113600b90468897005c8bb4449802e1b3a222c017248910be00b8ff88857005c3154407802e11321ffc017080d073600b81cc805b005c01643fd895a21021faccbd142634021f6c495092e16dc9df43d787423c321e3c77b0f7a16021e2d3c51e0d0e1e1c38ee0878709642f1880a875f110c1e442c988422084413881b0ffa1ba4297839905921d1c2d985b1079a000491f4245848a4e5c66a42afa5da0aba1c3d3c51a010df693983c886e3155c31c4245848a0dc493c840b108e49ec1bace171c1a0704704437186e2383a188c25101c909167078037062247341228231156204746f98e131f92385a122c24506220dd41be82eb1c190df601b91cd1c2d0dd601b91cd189a312c77682571e110d96221833086230dd4122831106ca3b72188ce0b06220dd601b903126a20dc47758ecf10923bd431d90311d9e06ac76e8ef90fda191c77d43719c1608cc122425786d6177c02184212492206c40c8257073e) (ReplayFast.packedGroup 6 0x40c4195862b014d1c962b593d68c57212470e40a781c60ce431583d102da01ec7f780a68c570ce40b683d100f6029c19582a3206201146df433981c60f447f68244865718ac21088190f0a20843e6881b0fde1ef41cf875501c60cac19c862b04e61d1a19cd32900760f44122827316521c941cb827d020207ec19c47258be601146b943399fd60c2c2ae926d1e060ce2195c75507a201ec08a85ab0c56108440c8785048a09cc3928b2906551d7e094830c8c5718ac3af90311c0518ae3af875500f60f4408a862b10923a4a315c0370eaa0f4403d8115048a09cc071840b00ea2f743b1876700920c340b380fd0ed618ac29381ef0ec118ae213882110461f343d6862a8ed721247444767909236123b1c0432676304c3b0845f10923a523b0c8491d211d7e151875507a20914071875f265209cc03a87611afe35cc35394051af6094c22f8d808ec340c4022475f80f60f4408a875908160c340948b5707a201ec08a824504e609040b38421115a208471685f71c3d1d664248d6e85470f443aa82a304891d567f680e2878716341e146ed9ed240c479042f98a6209120f5c1231009038e0f582f907a2038c1228dfd084220642cf8785165235e20f5c2f900f60f44071813d048a243440d87fd0dda07ac3a785f58aca17d41e4474f8b3e49ec6bf41eb845a243440c88070f0a14c401d85ab07a2023c0218c13110e4c3c0f58dff082a450c42380fd07e2012a376c3d101c60be4122890d0dda206c41685310b3e28d46b546ed921a20643c288871fc609446fb42f985f201ec1e880e3027a16ac3914087806e021a17cc07b07a2038c09e8245121a206c3fe82991bea221c01b8d6f0fa6021e2069351025e021a071c2f90e9e17bc376874f00764bdc17c80e3181a30443a8c2571c891d3e17c80e30be601143648d788e9b0c043a546ed85f2174c07142f981c61bb417c874700764bdc6fc859f1ad62fcc5f782568e8f17cc0228df7142635aa376cfc901c50be617c86ed0e5f51246fa46ed890e0cc401b942925ee387a198cc9520110be619582f9249637d2195c5f3046b011411a42f9890e010c89482f3a4963872165d0e327b1038e16586b901c50b2e07190311c061e6c72594530595038e07181c9006e49ec97b94531c960b2ca248e928597121c0848330839349ec73740e381c637dc0e48e3481c7038c6fe82cb230e1bb46b542cb9bfa0a146ff40e381c6461c16582f31af10b2e8c382cb289235ba165c62d01160be4150d4491c3d038e1508e6f1cd61034045851f091a32b41868e45083e001c07e830b01c50a86a2482851c4d07262438e3b011638bc0e482a106560b2c71e47259bea212470047239c4a1c664248e6c8ddb380c490840d01160c3407e8df51c0a37e4214863d07ce0cac70342f385e6389217cc30b05f11b8e8ae81ab0edd1b7e09c8b290dbb0c2c2fc87868db304e4185810101c1062e0c5827c8daf1f3413e46cf90923d0a358c5311c56387c2b281e88d171ac46c045f5873e177c9c89126875f15941d74285850a1092178c2f11b55174629484430be912ae20a84aa8b9712741ff4575a4963682150c109054107ae6c08b291c09062e82b90a8827b09140f580a7027a062c6728531088e19042a6860114950a4e0318cba83d7029c09e8ce10317091401d85cb0a6207ac149822d2286190c07e884707d60fc4486804b8422206441187850f5a3f8c1258291071e062c0659075003a012c02690e303ae40f47ec86388527172c122829303d614c42ba857b8e2a38e22bac05f24fe20643c291f1026e206c41685df0ba214c438a80430f6215d43458e2e8aeb085c2ba82371bee04745ff8e3724be1db418b80ad0af645ba366ca131c5d07ae0f580630c8635f20f5c5cb048a243440d82930be6177c41f9217008a07aa2e5c2930b9639b432186c9942638d22f7c0631af1172e2cf8d7885270a4c8188e7a85cb20643c285868527091417282930c76243440c87850c86161e8ae8e3a85270a4c7e0840d0086304c7dc84730c7a3afc7e281390a762e52255c49d0bde0ffa172c59f1afa18ec6bf42938c7639ba09ec24505ca04f41498cbb0956161c67444ab86d6355a149c2450956172c29882931076108a149c4ab0b96309402187b10a62243414988190d521e14702915d1c7a08c412b8e4c8b9712ac1b58e70895735e42988d812832108c40d882d095614c46b582310d1635ca255c5310846206c6b887bd073e16f4893826f000a12ac3a541eb9ad635cc08e8237156d04f617280a7048a172c09e8d531ac6161c665413d827a359c6aa81eb199904f61228649027a243440c8785197647648ae8d2e827b355c663813d1a4d1b16323854c8d7340c473745cb8b9609148188e7f121a20643c291d91afd1ac62068d6b170e2df46b945cb848a40c47e3857f1bc10b9612285cb014e0b942cf86b119c612042988ec08d63357448682859032201c142926a8d3345d440d45f78f9a2e1a2e5c0a70b3e3382172c0a70b3e33843e988fd19ca018c1228ce9121a20843e6881b00be0b945c38cd885cb1ef403b8ba719b2336c01c8049042e185c11c8fcf22de0ab415881db24aa178c12991b50352485c1148cd30612423a0f4c6eb0bee172a053c245022a0b94854881b0ffa2a04672861d0d620d2465d90a910361ff401a83cb0882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0c1258137016a113c355858b132210043858711112e11ec37289f1145e1d043a182950d6e079223dc18505d6393a20fcd5124920bac12589911c8d0f4e023864503d90d76023803b05250a160c281b703da0f44122803b17ee1f041ae4185808e07b401d863f19cd011e01d8185008e0a140f683d1048a2fdc6948415092614fc16692cf217a38fa0c2c233008f011c2f9803b0b11011e01d819503da0f4412281b7008e1b3c2c34047807607b42e9863b036e0f440f6851f08a200e430e81b907ca107c656881b1032207401e8001008e1ff44038811079a0f2c1e98689030a16b423d80cb00d5161e6648bc526850a1601d82850b1e16342c3458f850a00ec0f6858d1a4e355431e8d5906b641fa2c6d27f10321e14142803b22ba3362142c03b050a17cc2c4c04519750a1601d81ed0ba618ec0ca83d107ca00ec0f683d1048a06dc1ae926b050a00bc3678cc9178a25722c3ca131a4d15ce01d8501942633621b5cccd17a24d0a1aecbc1177e4d0c66341ed807633a40f6806306b907b60f6803b008a14020f6c1ed07e10d761b586c883db07b41ae8649007614063648043186a33621fec5351ab10d760f681b700760f441ae88fd00720ff4117821105950ff601d835d19962484695435d836e0f442c6835d045e0f9401c85a514810d7601d835d267632ea1aec03b19723302176c0132415081e2f585ca840b178c12991750c4e11fc388851283db17cc1e88245036e00ec0f688fd230e012410382172282032c05f8ce3007633a48ed81b70372206440e880710221144656851f08f211ec4f38a5507a6011c34482ed0b1e15cc3da82048547178ca0f420780c6461c103840900760f442e88d5a840f00ec908803b06ba00ec67041ed87a209140db803b0b56081c8c381ed1aba16341f28a40840f081c2d583d1048a018c32a84e108120f442c3420787a2091401d8207230e018c6ae8d290b1a0ff2103c03b050a037c6ab41ed8092455c01c93010b4a168c2c481ed04724a8a0dbc1b7272e0a8a0f8c1f1040d121624285008d9f461c65d435d86ba33a2366c535267d06de42481b68803105428984010c710b363f882cd026e113c61191f083a7201c43e844f0f0a47c409b841503a51ae60a592748b0f147c228858685cb0b946fa41b78d9a06dc35c82a2836f1ae40db924b0c921a2a366c6b906dd1b2601d8cba8d732ab40db434980c636aa0dbc349272e06da1a4d39706920a8a358ca131a3d1a2e01d8ce68693108440c878522ba0b8c9cb803b19ca00ec345834919d11a2e01d924b0ba618ec66745f5a4d6331a2f7c03b19d5174e0228ccc8ba3114428f86550b0f150c37b8a5326d2116c24a84d487e300ec674435d86ba4e120dbc03b19b1016e0db805a86df00ec67242c98926105429f82aa854700ec66b4065893244da01dc03b25e6019208ac78d04a22e5a071c39704a2210a025ca131c6d00ee025803b0d720452025c03b0096038c2f7424f8a9228fa071c0e3009600ec76486ab181a08c43a841e9822e450a025c5f3008a00ec6bc86c90077045401d807b07a2093c116914324f6022407e83eb07e2038c0f48117048a04f4298890d0b562064403874f261e012c73f41e9849e045401d822d01120fc41f5914301fa018c03d83d101c608c408b8245027a14c448685ab103620b41cf856523d607a40008d732482012c726424f8ba2045401d807b07a2038c06a859f0546091409e890d104220643e68785100e093c6bf8d71013e35cc34582c90c7a360a127c36f261e161c206915d049e38da151c0e3022a17445fd859f054635fa2e8c07b07a21744195813c8ba304543cd80e3001e13343cd82eb0d9916062fd84bd87ce1742257c26f095e2a2a212c4810a3212f421244cd85d635ca19cc89701ed0456266884906720454032807b07a204f40078d78899b389419cd449067204542334339822a0ce4424806507a213343018bfb048a243440d87bd1ade0bbc716924100123fdc70e44cd8be601146b74339a892019403d83d1027a003c08a8d6e849f11cc71e411580f60f4408a8245027a093c19c84cd0392023c4248580899b01ec1e88115027a093c12283390d9e1034021806508e6304c7354339921a206c3fe804324820a640218c1300ca38ac20682e59c5a38ac2398e26849f01ec1e88115027a09142e98065049e166c210881b073e20b42f982310d61093e298824f0d22387208ac065022e04548c782e50672212471543398ba60cae21082f390361ff42fa42e585ca019408b8115231e39bc1728065022e04548c7862c85cb174ca2482e506d638b2172d24b022a190c714411585ca0bcc08a42e59426045608a840d05470b94210411582fa0192053c1c11d51019603280e31fde0452032c11501c649e405380651bea07046fc411580ca0cac6fb40a7814e49ec0328e02814f038c19580651fda3a8c818832b01c601941e8824500ea01ec08a80a71b0e059c75281ef01be3a7a053cc7b1d3e117c752930f10124c4a032c0e30816019405383390546211c0b6807b07a20454210881b073e018c2668d6e80cb0a8c19c80a70656038c2058d7100920c3407e81291c5e14dc032841f1c6e206c97387970f7a04dc61b462b808a35c2053c62b014e0ce4071840b006e018c18682cf1afe03f436f8e4a8c5749ec053c32b1c76) (ReplayFast.packedGroup 6 0x11cc01d8e610076028c0728e23023e0032072c03b101a340a051c499081200ec0be811b14ea345c6a784510a4206ac8ae842904a21e1c3c583e70f7a20f42798221026e0c24369409780a600ec1198fed006e2f74721809702a247c43c5883d030210a412883e701ca4e0c6f940978076014c119803717ba390c2f3840900ea11147f68eb51dfe100409c81010db9003601a804303ca47c43c381ab04a2003404b80a3246d079602181372056028c371418186223a320a8c14120d5014e029815103c9055e0828dfa82a3106c1e94053830204bc204803b07a2012420c84772106461c029849502a2118c163844d22ae18f49a18157194e1ab431d845119361adc52b42c78c7600ec959877d0ffe0fc47314181825e102401d83d10bce18ec1f28181117a111416392b31dfe48ac6ca42c78bce10241e883e5117a1114163880d03c90b1e01d835d1ba506061e8863b07ca11ec097840900f600ec02484770cb6125424c845b03021134163863d15560a141de854b21222d742328b5e83033b4479b81811d190b1e2048477092e12542f387030472061431e85b706b60b1a23dd2430efa1ffc14c803b0c76398a177cc0b180e19e20f5c15910c903ae1778087006e07ac20680eb08ed107e6bb82ef19bd04be31d812e8803010c01d919b16523ad21f8c2991c4504be097863f07a700ec719435d807638444068e6084cb0504974412f8076398c0978265083608ca132d031007622b47114115822a0c3a050c10d24721e043bf87cd0f560e7413d80a1030d04be132803b1aee0f4c31e85f3025e00ec1e883e506ba461c4928545147d0f4e2f9812f007635dc31e812500760fc472f807b00760f4a1f8d343230e1acc3568b810a8a29721e9c3d107ca153422383f107a639a21f8c2390c2204d425843d3888e2c1c582853304990d768bf835d1e7e3cd47689239021a14cc1ce87810efe1f343d58187026e434474e436f80fe1e043e6877304f216cc2d785b5163d0d768bf8da686b7106431b9024858f0b1c3568ca7253e2acc3d242aba7660aaa164c4a50ab210ec01642ab8cda1294330858485530f944fd412f825e079214ac8ad1b2104be097803b1cc90a161428e42852722b46a442858736327c76f412f825e08ca132c03b1cc504be56f840d08ee40c4075c41900ee0124933907d006e0c3413280eb025e461c0a88559005a10ec057426399ca336412bc8ad19ad08ce01d8cde83cb00ec6bb41d382f614320dbc0451b7904f60248c1d204902d69a186652686106423b91870cd22c74252404784a205aa01ec301111d00ee9cb81e5007615fc01e403b807632ec0e980630fa604f40f280b50c8e011a05ac42110421f3401e803b19b22e1c66d40478bde00f40b6854b007606ec0db81e50af2011c20480b50e0608e430b8185277e45c436a84db069618543898ce2827b10844108867016a00ec09e8ce4840b10249c441ed8a7a28fa0e9c03b1976074c031842110461eb441088670f9a206c3de81b70b5600f403b8047092600ec0b687d30812105c1ff85d911fa017c01c821703ca14dc5d38cd904a645d45c38cdb0e0608e430b864703b623048b782b1055a17bc0d491b5073a08a41028309207203ec26e8cd301fa036c0c341e5816a0fc20e9c36f007632ec03184ad016a00ec09ecce9287e336205ac0b503a6190c1b740b5816a04f42b9868a827b00ec65d8063007604f465d41d383a6010c01e803b03ca304c67141e583a616ac05a804700760b343458ec90d56195c0f282a900762e8412b41e5807a02d42d581d3008e0b3424984150556195c021923f0b161a7c09b924904963b2422784010e22145409c85ab07a20f942108821104e011c01e81b70076084409b85ab19d6334c35b812127ba1d1481081711505074e3648063016a00ec09e84eb199904f602280b5808e00f40b680b5007606dc09e88fd0c7e179c0c2863d07360ef445c845f008618ec6098d5a827b00f405a8043182600ec67185ab008e0f4422f83e5117902d6210881b0f2e00ec0db803d008e02d42f3840902da017c67186c908ee125c24a8499027a3c045d38cdb0b6e061611c90ea827b00ec66940b58812124c23b8cba808f02d4023804307a200f40b6813d0076490467440b5808e010c01e816d0076304c352803d008e010c01d8c1319c6061401e816d008e243440c880710fa113c0218887007602d420a864503a6153424f8cf70bbe33ea0c2c03d02da011c4868819110e010c01d8c13030a33c4694849f03a506161198046816b011c01e803b016a18fc693863d1ab20d6c84a4047807632ec01d8ce1008e018c01d8cd907a200f40b6813d007a24344108867007650fc6744047816a00f4486881b0076011c024803d121a206c41685310076339c0c2941d2786334a0c2c39f257502d61e8803d02da04f401d85310b5605b41f284470c022dcc31e854c808f338c33e8ce6807b061402381b703da0f44122803b016a00f41088293008619141648d5f0bbe41fc40d9249073e092c4c893491c8d00f65fb81ed008e32b401e82630d9102d60c281b7008e0f44122803b06ba010c10883d3016a35642ef907f103649241cf824b13224d2469940b5807606dc1e88245008e07b40c2835d0086084414283d3083e17cc139927f0a52208440c88270f0a201c7f191f110fa)) (q (ReplayFast.packedGroup 6 0x1034887847f23fa040a0c5c10d24f6103408180d5055211cc721810f0316369c78f8f370282147486287a9105a44ba0c5c10301aa04341548e43021e103402385e700ea443c23f91fe821b03540238599021a3cd46a2917f1f3d043608180d5008e166408691bd1a91043608180d5021a062c8678d16821b0354086418b8ad61dc406a8cde821b043466f410381aa0d7470840d5808e16641ae818b00ea49ec01b80d5020625b45ee845f047a09946de8d8d1b861a9c6f2426584ca0aac6d58d850d4e368a155c0350ad6451c10093d710061b5c723423d9b22366c7418d988207035402385e70316103403a910f08fe16641ae823d055638a46ef80350592363408182e88593166471480350bce103403a910f08fe0aa46e1810f05d10aae06a875884cb36842328dba847b3644a248d9681ab011c0c58075006e49ec2cc835d01aa25b45ee845f02ca08f41558ca90592099403a845f12da1664762803717ba391c29b92c1251d099622f85270c7a0e6c1de8264859325b47508f6d08a238ba155c23d06ba011c06a896d031601d422f8165006e2f7493d88490c7a0e6c1de866304ca04e40a08e9084cb152c567423d86ba011c06a896d031601d422f927b0b3208f4787851f0b3225b493d8ee500ea117c78781510592489a11ec23d1092108476a881902a20b2211ececb1d063b8a06ac0470b320354714803524d639b206ac4ad008e062c01b927b0b32013c30e80d5047a13844248e25109210342f9888705c908f62068075094a212421088230f5a099411e82aa84cb09947a084d11e55099629888870ed6099474844a58962221c48687491d0d035625680470bce062c2068075221e00dc93d8411009e0d7415484731092108440c87850fca03547a08527094903560c5840d0842206442480d50be6187417284ad0a621f943c2818b081a11cc15480470bce01d4887803724f61044027835d094b151c25244b19eca119479044ad808e16641ae84ad1c52512478344ad86ba212470442c98f0a094404a42ab8bce443c20882ab0c36112416444a588fe01d42f38141012a13d412587110c7a18e41cd83bd159e03c4287418b808e16641ae83f112da062c25284ad1afa12c48bf8d84896303fc93e87710c7a1dec2b5881b212a36ca256c0331b2240446cd44a59976062e9cb804707e216641ae818b08be11ec672863f004a21243fb88a304a2224223dccff109234220c5c04707e225b42cc835d02ca11ec2528d5b1952062a252c35d008e16641f8896d02ca11ec4248d1b0282062e293818b13ad11ee67f8d091a0e00d48a387ff103a4f1c31e8d0e88cb00d43924463a38e0f82153c0351a0e342497a914684fb364c9eb410184a20a9a023c63b06ba003431f8101008e3cbc6e28f511f0a3bcc128827d1d56118c69b80370c7a2f747c58f81073a14e43fa4463801a3e1407f81e484fb08040d5800d055234dc2b58fd6808f18fc1ae800d048a011c13e8f1d1b4a3a2c29b842702720944949881884fb003472b835d04f9011e1ae8245020218fc00682a908c6345478e8da50a6e011c213446385520914006827d1a7a0f4e01887d0855300dc04f427da87209120c5c63d0a9504060068e51001a18fc1ae82450552040478e8da51e522964745410186ba091431f800d0316003431f82a906ba09141e9827d1eae3dd47578397020209445ef427d80ea119422f853708f6080421388210f9a09f4231447b9c5e3d542288e9888cb1194100847b1ee6221c753447b84fa1f243e687970f7a208448686d91d5911967a988871d310aa600685e705521034217835d048a18fc2328f1d1b4a3ca4799839704a205049994465801a0aa41ae82450c7e11940c5cdb51b82372c100818a88cb179c206842f001a395c122800d1c62395410082510f4d118e717820126310aa631f823f05511146080888920c10f4e1ae800d048a0d969628cdc86bb0d74206830d01fa3fb493d80750bce0f4c2cc910f08fe0d947118e33115a398a1b2c45106ca3892228c719006a0ba2164c2c9094a10dc47d43d3801a39441ae8fed001a3884a248e5286bb0f4c1ae85990c7e114422dce230b3245fc73144519a2e35244568d24889b15ac9ce93c687a70f4c1ae8599089a18f422893791bdd11468bf93791b6511361e9835d0b32332c65f856b0532200c3b9863f0c7a330466882010b710f4e1ae83f10b320f4c9cb863f274e25b42288d2b19f2356c8ed88190f0a1132228c63f274e108440d88190ffa1e1414c8d1119de346c226c25123110f4e1ae863f0c7a16649cb83d3083e34ac6b2907f10421f341288628883f108440d87fd0532335a1f8d39707e110069758fb887e30d742cc8cd7006a21249358d5287a734d44248d1286bb18ec006835d001a4e5c1ad435d9e5e34dc8bf8f8486b734f44248d14858f476c7cc429382660ea444f4097890e110c29482e9012e12ea12bc4870bad08ce12b8ce480cb102408d806483cb15ac3b8416784724ed2097c44920a50396204849908ed003631f800c80e73f7c03940538256227a006c00d2062014a04bc82b00061dda029c0530465003609780530076003420f803b1c66003420480530076179c04b80751fda00dc2228bdd1c86028c6ca8d891ba6148c3ca40a39fda059a04bc03b1a2e18ec149400d807638cc02980970812) (ReplayFast.packedGroup 6 0xea44d840a38e1e1d9407a40818016013c17b80390bce184c0e581c7002e464403483b502c602e407880ef085e4e840694031801618f431f85e7014602748148031026a04cc22380810c1e10bc2a280e9924a27fa040c00b0072077c013809d042a013c2f3861b0d46020407981990772282484d831b01d201aa079c2bb07ad02060928411009e0a9c2ad81a5112e423a018c00b0072077c013809d042a0a4c20885e70062183c224817b228a020414183b9067a18e41bf80f3075226ec1ec89be81030f3c0408473080102062a289250bd100c6005803903be009c460809d0bce186c9df800b042a00c41de90370772282418d870f07523f440844031801607dc0d2889701e600c41d4808081470a4c0928411009e0a9c005863d0ab6184c3089191014604d409991570942111c0b986a2814718f4149861302f6464430881250822013c153800b0ab6028c0e6843b205207dc14482d1088e09dc05741f785760f4a0bdc04f082218bc20383e081471844309800b00720494208804f054e18f42ad806903ba008c223902723220d5435183a905c2028c0bd854503ed0bde01c821505ee01a2200c3a91372271439a89c887e3439c72143d79c9e27e48d08a0487a7393c58c83cf1372271c0e5833313690f3e7278b1913610f16308922e86cb393c274808c83ef27044db89b503ee13a2051c3a901450d764fc873b14090a4e03c8292825f1844307812f0139098e22381330c7a1044153800b06aa03bc9df916f01f6225c3f389250552098c73e40ef80f2179c309801701de443a1aac079024a156c2f3809d0d46184c250910e868b2aa4553872d154902067218e4f0a6a109c40d877b0102336a192c52f0a4a4e5c6a842e990722a5454d8329152d0b965168a69065228da15dca3b0576289451b42df88220a9c09281a1031e0b4c1558678859329ac4ed84ef14ad028e4d789c3136e27144e389c90b66028a131cad915762c5a0d2c04f082218bc80f83e0831f104422a849b07c218bc28940e9983618f4005855b0822179c0749037031e18e43f385c309ca24941b98e4681d30694074838d04c50aae24e859080571044317802a84c706041314175948a290c3968a468213393c0848174855318545f58b990e622daa153c6b31fa509de35184a084c7098c727426588224fa416b426386c628ea11ec219047a0cb45b38a7308d22da211eca6f167e11a45a04219969629c42348b4c837f1f549a1418b83162d1c5ac418b83160ccc1968b4e83172cec1948b428303248c2388329066628720bac9b503ee26da084c175021235620bac111020a3b0a0aec83915322a5c54d8369152904260848cfc821b3efc1eb41038dfe19e207fc39920d103ae39e83291c9d028e3968c9280cf0e34923404789424642018c9f513ee0c944fc402b8a0e0f82005c00b00c600c403380470056116a033c02b19bd011e0068e510057002c0318031001600ac02383f0805700340158e20808f1664024841900ee420c03390248057002c031802b0063028c075402b81fe0f4c07f8031008e166400580770056461c22f92430efa1ffc8a383c4805703fc018800b008e00ac921877d0ffe451c08141078cea026a081c599020e012420c80772106409403381030801041e9758ec48207121c08382e880cf24bc089806681ff011c005859901aa22b467240d580c63362033d2a124c20f82023c047048a0f4c00688490c7634f2023c00b009210640069187204a092c0238067134a18ec9758f9680cf018c7184047801a3372015c00b00c6003401583650b324b14131402b8016039435c8063048a1664023815d1d3a092c1c3802b078a3422015c9a50055011e35c82450b32011c8bf83c4808f0a9c682402b915a3402005c04701aa04344b6800b00ea49ec01b8bdd08be390c0158da71e6e060478f402b81aa002c0868103008e25b42cc8067005601d422f803717ba390c93d8dd51f4e0c447af402b808e166406a810d12da040c005807508be019c01a803717ba390c93d856b0056374c6db8201037e4a9c780402b86ba011c2cc80d5021a25b4081800b00ea117c0338165125e125c01b8bdd00ea117c93d81390ad6390c18f81751eba0e5c100830b15962af4566802b1585019e01a803717ba390c93d8d891d363adc1cb856b040209440df87cb04ed002e0818047021a25b420480d50b320d7400580fd15561c0c0c5806708be27a4498843f26da23440f280ff1d6e15ac1e741e59a921adc6a7406792da18fc0b2806683173a3407f8d1680cf25b42cc806701fe45fc75b406792da16646a48cc519e6351c692856b027208044ec88a3139624bc2e689db0a46275c4e884c300ce274c23a89a88017040c023810d12da03542cc800b1c46117c2538cdf03160c8c31f8703004a227c46a88a906aa0d141a788b1116a22e416f86870d8e0e749ad418b9c86062c0f28dd4831708643bc8fdd0f021f0c0f286d91d6d002e0818047021a25b406a800b1d1a345c6d38b131e6d002e0818047021a25b406a8599006a062c6628dd51b12374c31f8db72126002c251418b808e04344b6810301aa16640c5856b0ee2337a0c5cd491d6e2c4c7d341759e023f843cc410d821a035472f410d821a00dc08180d506ba062c0ba823d1d1a02c46d3417581fa20140ba423d806a011c2f3810d00ea))) (q (q (ReplayFast.packedGroup 6 0xe041bf805316f2426c03486d10102072c077408182d224cc7238e4f05921cb446a4053809e455c1dc83812046414426d84d506ca4a74040401b8072102411c8185024e0e8c26e84db0036065c034885901921eca023c0170c7e104402782a7001600e401884090ab6179c24b8495220216dc0c2861b2046011c5bc84c3255a01a2023c00b0062005c208804f054e125c24a85b70072408c31f85e7030a455c1dc82d108ba0dfc9aa84d7037e3fb427280471abe4e5c7d64047866e0234076853504a2374a00bc0470016005c01180eb0072182430881df03b60bd49dd40478c7a005c201807501d6002c01884090bce011c029861b0182072c0798e4f1172235419988b081e7002c853807511ce225c077c081025903060058031081203ac00b80750806011c0298023009e00e40ee806915c2454426e40478c7e011c0184053802e03ac306800b0afa1aec011804f006225b402981d101822bbc4628e4e81830c740794053a2ae00e48bd401781d6104402782a7001600c44b684090ab6179c87e910f092e125488085b70c7a05dc17080170a96014c096854b031604ac17484d91d0a10fc5c581bb1a0e14846874017801600e4208804f054e06fc01884090bce156c87e910f0c7a05ec88080eb0c7e25b40b68409092e013c15384950b6e186c17081770be603bc09681030d42005c4de8163141603040a28e69026a109c40d877b256633aa0a2c1450a2a11b20a2c2a9098e054c1cc834502ba055c0f28cc519e6351c0a28ad082bb109c40d877b256608641978ce50d6e2dc20a9ce330d863362081c6a30992130c0ae818b0206381c0828cea820714d40ab85211a8d03be24b804f054e12542db82e102ee21b40b9936d204e0b1422e81031c9e08f473480ef026b147c9cb8d5e820712540b982c508ba409c9b6886d020604b41cc823c825b13a40e74103892a05cc162845d204e4db44368e2f047a03b4077c18b098e0ba40f18327066a2cf2076c5210a6a3d72075c411009e0a9c00580310ab6179c02bc239030a15f402b40e98f3a0ef463c83b8817b117c9d3853f18f2232481a88b51172235431e80ea80af4404454892e80a71a848f6404792da1024497847720e222e4451839b1be633b464e810500a500c6005855b082200c411c8039009e0a9c023863d27e2015c074854d017a04340768211077e0e041bf812d0fce063c08140ed8472179c04e916f20da0cec22393bf055646b463340bd801618f42a6803904724fc4208804f054e156c05e871f025a03b433c8455264103b611c82b10dfe0d7c1c287e6817b002c31e854d01da085401c823927e22304208804f054e156c16d8459017a03bc37f86f30cf2126c13140efa77e314a076c00b007208e49f88411009e156c0b3809d056201a4069876508b2074c0e3407980f2093a02bc00b007200c411c804727e2230431e8411009e0a9c2ad85e70c7e03a4223810904ca03b409a8fdf05b603bc0a98057004e077c836834b05bd04d6208871f02b204b433c8455246904b62f386f3062a0aaa077c03904724fc44608411009e0a9c2ad85e71fbe0b6c0a98057004e02ac0ef867903421bcc0e240ed85621bfc35140478062182c023800b0472104402782a70bce049409a4047808e002c01882390c7a02a62a489ff00f303b403c40478016156c2be80390c16011c01882390c7a00342f982770d7a03a405483a301de06440ca812d192230cc652852b099d0646208804f054e179c00d81a50f66443c0a9802100ad03be1d182888153002c11c932d0ab615f401c80470822013c15385f301de02a40c886770ce2065417741918c12179c208804f054e0694887802103a208e41b3835f0336064402b818f03ed02a611c863d0bce51340d2910f0042008c0eb8447235a16dc37982ab0e3a0d0447380a911d503be0058239265a156c2be8039008e104402782a70bce03bc0e88209024a182401581a506be16dc0f589a10952116482140ef847218f42f3944d034a443c01181d7088e182401580ef0b6e02a4155834111ed0a2601c8411009e0a9c11c944d003601a213bd02104cb085415683ab01a20c1a131c459015610f20fbc5b7062a1eca0e3c4592585006e067801b0d6a3f7a0e2c341055500ae20884550936142c8878509003200aa09ac135034b126c44a41359152443a086c2fb02cd04264369029013903a631e8545001600c411c863d01d103c687683630bd21cfc53540ef8022008c49b88d881db03bc0768e6081df14ec1d085251e0903b628d8e5e81b30d7450140b98a32357a054c8851c0d028e55f852717a500c60059031006101e60868e68808f104402782a700f2215c0234031801600c42be863f0ab6179c092860b04ca011c09983a9006218344d84081916a22c419688d48027004c954404780f2011a018c411009e0a9c00580390c7a18fc2f9829300620fcc17b93bb056e19843508081014604d4099816d0172071401680a901b203b407380ef01e2066484d87e7151903c615d8e4f05ca27e4502836913ed03be208862f0e3e4eba05cc00b007218fc31e8031052602040518135009e0bdc9dd83f300d206640c6819b04c5028e05180b9038a013c17b93bb277e0fcc1498411054e036407781f705a60dfc07b40ef834a0ce2051c04f05ee4eec9df88c1007201a48b780a30173) (ReplayFast.packedGroup 6 0x26c40888d3680a717cc006801703aa006400580210072006c308834d03be0f949e78079033e249451f40518036002c00680170be6075400c83c50043002c81880210be6003400b81d50032014422f83e50c2224a2028c021082a006c2f9800d002e075400c800b0c7e00e402b8077230e012403380bd04ce014c04d80510f6631fc0bf8bbb0a06312204dc4150c22183c097809d22de11cc1ac81f1111a2a1202bc01707ca17cc006801703aa0064005801b004218fc01c86110c1e023482485e71462290c02b80a0811b10542f3809d03b61a6c16b80230366081c2a7407196122c342d68b0a80cf21b483990490d1e059c04e87090c32131202bc8bd0e7e1cd451f846b148d008600590310be6003400b81d50032184400680170036008431f85f303aa006438180572092020402380670a2a0232033c4090bce002c31f85f3001a005c0ea80190e06011c03380c100e20e6435786350c5e249c63890fc80cf0cfc07740218be6003400b81d50032184403385f3001a005c0ea8019001600842a4860f0169008603380570be6003400b81d50032020401085f3001a005c0ea8019209203c2033c63f001a005c0338081008e04b4046c0ef073227e2033c0a90be6003400b81d5003202341ac8e5d0a8a17cc006801703aa006402b904901e2019c0d1408d8a8a002c01c801b03be06cc01185f3001a005c0ea80190de61bfc307863f00ae412472e808d0c6a03c2046c5f3001a005c0ea85e705ae0ffc33c8433086e2972038c39915fe1ccc58140578016005c2f9800d03aa0064308801b02050086923838d07163a7200ecf851f2e452c69e401b8be6003400b81d50c12006631e80ed001a005c00585e700ae05dc055863f0036008430d8239082a02340758157002e002c02b802100724f6400c801d257a0ed403840578156183402b88a9013502ae010801b0016182c31f80ab017701248c38267077a04341df40ab802e0f9400580170036105401080390c16184c31f9023001a103420480ab077a02f4086887b077e04c41bd837f02560d2c7e8925f111902ae305800b002e006c01080390c262304811800d081a102443d8215014205d4357871f1fbe4e2a050cf8b1a864dfc7ca408d92c6159c1fd82ff0cbe4d5453640218c7a03b42f3801b082a002c05580bb0c3608e4006801702ee03ac239808d0142008205dc00b001a005c2f380ab02ee184c08480ba806300c433c40bb961e2bec586873b01d502864bf89550e7625ea010c45f07fe0b8401040539a7a3d5c77a8f8f00a60282055c01707ca002c00b800d0c16183402b80eb013602ac18181d111ce1f640a240ab8c16002c01c809b003201b204dc00b0036105400b800d0bce0ffc06c81a48063085410487b3171e440c7ef845701560322010c1331c820ea454f8ab506522a8a00dc63d001640c400d800b006200840728049083208e431f8017001a020481287db0c6e026c083934322ae1ab41dc82ba8137012404d87db00ee00e416282d9017603140e1911c81833d442928f548043002c01882390c7e003400b801b02a603041de8409026a057401083e52046291439c8a4282bb067c1f2902300e2055e81b81748043008443682ff108a0dca0a9cf8b1a8638fc6e8825102d60b1a060c63f0062003400580170472030409a839907ca28c2046c86d07ca40a481384fe8063006c204800d002e03ac0a985e70c361a3400b83e50061008646480210119054e2f3800d002e006c204800b0c3603ac2be857720420aec3579101118a10aa06ccbbb272e31fa00dc00b2062002c00d82390c7e005c0068081025a04d4077839901e61ba451c8a61077a067406c89c681e73e049cb8d3881df3d443618d2281b30fc49cb8cdc8037006c00580390c7e005c00683f901b20124812824b209603cc5dd8c6d18fe321c6458c8900660dbc9ae40d9803618fc00b800b001a03bc48180d9071e040c0fd8e310ea6337206cc14510da036472e410380720b2a077c00d002e0fe400588c1080a00e40a98103025621b40778e5c82a7003400b800b1cba042415d414595de1be409ace43272e34c2096c32509d234dc7c190b71f0104ae2f381df20ee0dc2081c5e722de438c0f882690c71006e306801a81e70f94429401b81e6006c26b860b115210aa00dc00d0016005c2ae857d1206006c06c80ea81e7003400b902101d60f940ba40ef940628143968a0681db005c1f240eb9f164e5c6a140c19ea24e5c69140bd9f163e546a185031df502067c58d4325d63e6202bd0310015014e7c2852f1f1d011e7218d3125d6391a018c8bd02ea008626b842a803721b42b3802106be006a015d2b51a790086436856715dd006e7218d311ee6391c019935c802f18ec0928031002e117c005801b08221bc437e80210926013c15384090ab6179c33c91ad099600aa00dc1250c7a00c400b845f001618fc03a801b11aa011c85388b911a21cec029828507364e5c6874053847222a200dc0310016005c027896d22ae18f463c93a70c7e0ee405e4017824a104402782a7001600e401884090ab6179c00b801b0dfa1c0c87e80230c12184482f81de8037005c31f801b0c7a011e208804f054e002c018855b0bce015c1de401b8c7a002c01c8411009e0a9c0188fed002e18fc20485e7008e24bc010801b20a2455c81183b905a2)) (q (ReplayFast.packedGroup 6 0x339406f8cdc8193162c4204085810a33849cb8030810b00c402c8085001632ec0768ce8817314bc05c408580b200c465d8a1319cd01b60b3807e80b34dfc018c1fb0062003c8c380450b3e103418680fd033900c60fd80370062002c5fd9351037500c672f803103f601643cd932d1cca1b9422394230e5601b40e7893f068e2942036c92500d71514525405980621cac721870b0dd2508c89f40319cd200c472f8e6500b207ec10b844728461e6c72186eb147a171c0e8811702fa01b41f7806a80db1d74528406b94a21d6c8ca81a705da03449dd403180d601643209423019207ec02c80370062013c1f186cb0b820f741f5830d086a0222018ce6501ae0ec401885410232073a018c1fb00b2190406b8123061a0fbc01b8447284602140188149261a09c479b848100d905261368125060a2cd411d8ca281af390c73285ff1c4503267d08fa3003e3cd2042d3d1066201b66d38f3d01923cba035cddb1f6a287c79f405983f60864328824f1cbe111ca11879b1c86072c0e6806b00b21bac732406b9c86277c0e14059824a016418683ef0822013c153803700ea21ac0a4806b00da035c1d3814d03461d6c528406d91f6242c777406b861a0fbc0a4803700d208243d983a725f50166208804f054e00dc02c859500d601b40428fde839b03f408b81c2810b00dc03a830d010a0fbc0e6871b1215093e2c19423088e093c12d88ad1f5d096e92b8a4c849f369c714861f1e75028638980a0847b002c11d82511bb1086632b800b0ca9059e3c081670ef107ee66f9423171504be959877d0ffe04bc0b741f7a5661e043e6931883e307c46d38f3d03f638a20f8c1f11bb237142ea8dd483e307c461881f680533cbc6d380291e7904be92b812f1e75085665f9449198d081e34a8e2882d7095401d8fed02d634c4237862882d709540b5907e83f74cec79741f783e245fc79e41f19f0a00a47d841eba04e45c4814902115f1079e01d8d1483cb00ec71041e38e5610e420e881b105a0e7c3fe90091e421b942c041e19426330a0efc03b06b504f629a86b70ae241fa06cc7790f0a1e0443387cd180a302406c813c83bb00ec6ba4097812e3d9c7b582810dd9076e01d8dc683af20b43fe8e3b1c6a37dc25e921683ab477c71c41d3a6ea4ac20ddce5f1c8637ec0dd8e6683a350a46fd41cf9bf6388c2438330838739946fd8e630dd6121c0e141cb87ca28f20e3c0cb0289071622183e88387110c2b2837c8233053c08c81a2837f38fc7da8d4f0d0a376a029c48100a506960d28e708343068439782a10377178c12982fc8343068472641af835e38d20d9ce371c7a38e406f8e30835f38bc04bc0971bed06967358e251bfa1234a1541a1812e38120cfc03b1f25067672f93d11cc2145c5b68e22832f00ec6a04191a4d60444101418f80920f8c9f493fa80071464240926f00063a020c5c5991c79061e28e848103c2061c948882a830f050424081e1021e20ac41a87850fca1e443d6919b2616025427a85dd030e010492e837704b506163e08f531e4201146558db882ff08ec8e8417b8076348a0bbc3eb07ee064a0bac03b1c6105ce7b385991ed505a6375842481e703cc40d41678f9a219c3c280d882c706bc37741338a4e04ca0aed24b1b49055e293871482ab470466541538076492c68a41478076330a0a2c21700dd04f673185991ccd007e2ed801e826b3fb466f41338572109a098c8190f0a3104935412fa2fe3eba096ca131b8d04ae58a8c1281eb110c8fa883101e903260648ffe822319ac43a4105820a4a42086c03b1cb1042602a8413250208749d78eee820b220c27691e4820700ec66e40ff9ffe3eca018c14d062600c207bca89102d03d624085170dd612e2079c009284d03c693580f1006a3c8a078c79b05d6391a077c3e3187903b69358001186903ae12a8ec681d31a447de40e5806e0f8c43840e18b323dba06cc5db04aa0b741458ffd11063ffc8f2932b0c4a079c96f803f06f2456a060c7c30f9a177c060825122b22262064c78f053903062ef826f04a24a144ce40bd873a02ee12983c7216102d6410881910ce1f9427840ab801633a2041c10506160f54041824b0f021de404c87c31fba04dc07040a986923c8a050c25300ad026e393935302aa0262046c00b1c79020692190190c5101e6389825500af178c02b932280e3490c3c087c32645019e3e1911680af4c1431340538356178c12c911a80a3096404940479a9e3edc88c8dda8063046407b402181ea03dc1a18012803b3e246a6841b1bb1002e31d800a8037018c09e4019a042042200bc0492281004601c8706801b1a74390400b8c7a002c81885f3001a005c0ea801900621c0c010800b003a117c0088023003618fc074401d8be6003400b81d5003200c4378802113ba006c04083e5002e17cc00681d5003218440a380470c6201c400e40478be6003400b81d50032051c2f38929161a2c4425a8733160d00c601085f3001a005c0ea8019001600c431f80470c1202ea018c0210be6003400b81d50032002c02384150c7e00e4304805104121844029834d02561abc018828e80a71844141903710de414c095403180721bfc379834d07460af401840518c1200e4308860f0119011e2f9800d002e075400c80210c7e01440fd861100a63974023812d13fe03bc84d80f301fe) (ReplayFast.packedGroup 6 0x6c00b8219001e00a400e8fed256234ac696843f00e31594846401d8052006c00b800f003a1e6c180805900b73da4a248f2480b3495c64b83c88053005c007802900633fb466c4029801e38bc71d800f1c6a0bac00d401d9a5634b41958d268037003c7194017a72e003c7af800f1b6e005c88c8f62802f003c00590df1ec1003e0078fed002e00748c38045001600c400d864701ad006e007801d008a102400580290222012401c812504324f642a186f7041219fc00d83f714ea13540cc818d170240cc3b482750131007600b8029001e00c400e80ef007f3fb4081401d8062005c014800f1fda049410c8543007e049c95883b1003a10fc32881a3026e0a341b58ccb0aca21748e0403f801e00c400b8fed007e32ec7f682510842206c40c87bd0f0a024c0048ff719d100fe7f6800b19763fb45098d61179a2f3c72582510842206c41088190f7a1ff43e6878518824cac13c827b061e0f343a581fd0722002401f855f0ad2088c3f185e508821962018c00f002e04d200ec00b0061005e0199219001e00740228409001600a402c8017042e15e402d82390e0623041fc801a80b700cc72180831bf6126408d927702962f0c04c916f05da45a415984dc80b3003c014801d008a10240058111009200e410c93d90a861bdc104801b07ee433202bc2531bd9011e03e84208063102437b8543024a08e49d392e303262bd48af8497092a4efc3b486ad0b6d00769cb8d77006200a4007801d01de013c09282190ca21bdc204823d008e390c11c817703260a9c1f640478ca2086437b84090a864e6c019911907aa3aea00ec031001e3fb488c801c8063002c0188599008e375c86f8dd4808f003c00580310b3208640e98e431cca4acc0608780806335dc20d8e50805300a40078fed0062335c7f6804700b2016c03883e300ae333c2f1825328264c8c09d8ccd0f7a162c323886326063344883840f1991015e0238fed00b2016c03883e304a201e4323807f264604ec02b942b06a2467c80a858b084e138c3e3930304f6103c39b8d5e80ff3fb46744079808e3fb402c805b00e209441f1826d04862b9a038c2190ca2150c37b8409273601c465f83531a4101c603888ad199501c64248d6317962f1c67c942b028611fc0c98d3480b7002c2cc805b0d6232fa02dc05b19961f84666405b9092287c6b040599a2e33140d58a1f1a96002c6a6911702761efc2c587af1fe635241f186472606103c03c4047809e04948c38045249e063c2098875001610248eb8219043a150c37b83e108ba044c21884d480634e5c014804f001e04940188045031e104c43a800b0812086410e85430dee0f8408990cc806300a40078fed00b200c402d8647008e026c03881ab279200cc6ec8ca103ee01fc12881ff0f021de404087cd0f861e14721827b2262088418793a7072617943608fab0fd246243f9405b80b6026e6d391191e79016e0d5805b22324c8c9bb8dd480b737647d8820103ed00c6018865080b300cc1e8800b0b32016479d90dd014901668828faf01362692014c05b001e3fb40148059230e0114005864700f2035e6758ce90bc6094c67180a1a20e4e949e340799a2e351c6a680a11a9d0166014805b001e3fb406b80d90016191c02c93a70076330c68a8d431a8201e469d40599fda016206cc03b1986345450f8d3e81af00a40078fed198a345c69b8043143e352c005817f1a9900a602d8033005248648c380450016191c7308e671c46094c02b87131cd100a60078fed00b600a49cb803301b2035c0058647274e0074023823b2232015c3898dd281b3369c1dd8f2e81af00cc8828dd707763e1a014d397005102e62ef93fc8053016c0078fed1c8602e400e8029047600c43238081008d02e60058641037e00cc03f87810a221f3431490d9013709446eb405b801e026c10c8fed01ae016c0ef8cc51a2e34dc6a48a1f0baa02e206bc6fb07624ac40bb81270a8601240228b1d0fb6069c53a8ae3092e0c8204dc00f1fda026c11940b99a96002c6a6409b801e3fb411f82190a86016c02284090dee4e6c9cb8e4307ca0abc58790cd15e20b841968af680b700cc90c81f1001604ba02cc1471fda00ec6a0816b1a8500c695987810a2200c402c8dd71bb247146d34059a56616ac06c8e6480634acc3be87ff02de4acc3bc8785005215bc7c380ff1bad003e02c805b001e461c01b8031008a167c005840d26a20c3407e81a5001e068202dc03100b2026c02d800b17f640c401b9351081a0c3407e80b91af200c402c805b00162fec818803726a2103418680fd034102e613681a104a2283c1f1872280b7016404d804f006e01d405c83e301de1b2c992820d0b82033c98183df081e2a3c485867300b502e605c8d7901ae016401880b91afe1e6c26640d78172035c6f588ad1b5d035e2ef91211add02e6018842110321e14509945318821d2a04dc059006e00c404d800b081a2fec8189351061a03f40d0819f03b600ec6408c851d5a050c7b9409b8062026c02c80b90f3600c401d8421103620b41cf87fd1cb2390425e90f6817300c401d8e592496388204dc03b025a3e4202cc03100b24e5c67040858076394a02cc085006201640c88085230e0114005803100b2035c323809b017233a46718545088e110c42d8cea81af02148c38045001600c402c819719c6)))) (q (q (q (ReplayFast.packedGroup 6 0x17e2c18c03140100860068013008a0fd2009c007001a004c03a803708160b3c9798847061a12ac22280fd063e17641ba802100be1664322858324ae28ac0788c9325a6425202fc4450bb200ec720803b01ba0704745402180c6031a009c0631976001c081859919ca003404a80070206013c66a8415054e084402f84930aca30b48f584210496000440d8819073e1ff43c283c92452024421f81370fe2026c1158cd302424f740108013155e1364950855101010256003800d012a16646018203272502b601a9392812b079ca1a8244800f0034003809501a201140568a131b01057687480730f8d02b60688ee900763d642ef80ad0a6e434c7b8411ba4963b62079cee9286a3c9a068c0d126520114079811b081e284c0aa815d07c64c0c2c5816b84a623fa0aec4210ac620842b287cd1b86015e02b90e882ab094c68588ff1b36162c1f19302823703cc068811b0489054e0a98b868237011401d9329142637041cb811a82a7483c3e340f381e602b401f85630aca06da056c40b00ea124c20783ff009e0f8c98185550be21974224853d015a1352079c045007600fc6da40d388161d7a068c04501a6103c07980d7046a0954616924b1c520f8c981858b01a1035e06b924b188630fc07c40f3807e15d2069c0d30489036608f84da81a700ec069815d01a21aa401d924b18b203e2069c03b24963c72068c25501d621a443387cf0f1e208413d91e502f2108a059c25511fd025604a80b301de33a400385db008a108440d8821073e219c0ec8cd902aa095461680d08167001c0594095800e02549258d20812b0114925809481a334ac5e380f88167065c01d8d23176a2ee402280f9198502566888baf175603e465f4007800e49e46748007012a00e40068103081e02cc0a283e313aa4c0c22c80d30b7625a2059c06319ca32ec12c8c2c814f107c67240078926001c20780b300ea00dc979840b06da211c1ff85830db60344053925714560c2c70f87e11ef903460318563007e2bca059cce9000e02540778ce50aca158a04ad24b19ad001e0038fef00c6065c01d803f198501ce3c29015171100fe12c85db084203cc9244007801a0914031815325e6102c18680fd007e00ec2ef8dcf1d62001c1858f76807f4bcc031803b0cce036404a8e8a801b003c29f8125007e013c20782a7001a31e404b8073075a407409380cf01a23f7c0d1888104ba168447d81f908aa141c0da80b30c71025e0278125007208448ab91110c4501ce006803f0b32003c29f8fed0b0619146018247162e14d4675400d801e00fc027840f054e049429f8fed001a0f8c10d93592606167403983a502b2068c851812707165162006c00f007e013c20782a7024a14fc0b582111fce455c83a8097075a049c4c8822b0346193c1c492b1001a230204bc03f081e14fc7f6918719b605dc0a78383012d05de6728ce91976334c2ed928d0616096442a9015044905be0d89357097e1ad20b5cfed19ca1f847f68cd682cf003c70b4161801e382a0adc03b1eaa177c9b3414d8a520ff20a5c04925ce105c0b090252196082c13541499c6e24f46fb412f84b21892091c5290a6e3412082d1db1042206443387850209046e129884280c308040d5806080af094402b411985e6109a08bd26b1aa9044e9358fc6822314c42938ddc820f0d5c6c740ff986a00043a540f984aa30b401d8421186a45cc47f88210002010443393930e96220c2b6856125ba10b479c40f78016396a078d21f201d03761858007827217e43c392290012001c06e822681cf1bac2218cae8143178c12c80a0815b103c05640df8ef61ff493483cb079a03f4085843f0aba3fd472740db8d321082063c0db1afd03164248cbe80ab01542098875020e031c23180c4814f029c74a40db9ade07046b940d99b4a07046e040d79b3a492c6c840c18eb235f2056d03907b5029609c919e80ff178c03f409584b2176c21092491036206400487bd0f0a4a4411480db0129026e66d90d919d5025e0a786d28127147c29b8f10811701542098875249e4a043ed815b01ce1812041c4a70105021e8eb841300aa4fa403b826b058607d41f0890b03e5020e29882c0810313ec31c4079821e01e40c3407f84b2441a03ed3b7222d01e6372842480bb09642f1849f0eda03e409b830917c2273a009c76d24be02b4009916f062e18ca02dd2570b062762018c049076e03dc03440298dd615bc8fa802910060f9ca064029a4e647d200ed1cf010d005e01d8f52801f005c007801d1fda10345fd808b061a03f40d78e32802f1f4c00b401b87d64c0a00bc017001e00747f6801b0052191c818843906021d5c70e4029803a00dc00b802902460c341f5803107c61b2c2e09302806300740148123061a0fbc1f580370f36006c7f68017001e049402d81e3030a38fc32083b104da00c42a08119208a1c6c0d381a323e63bf47ef83051c62017409b85bf03ae07e440d81a924fe36e45498f6a806303c47b24029803a3fb401b8017001e04947178029009e03bc2cc83e30d964a2470e8653055e08342e085c9019e0c0422383df0d662a3c1d386610cde38ec386856f168a2e4c1998b628053003c0ba801a803b003c00d939719b1005e00b800f0062007400585f30036003c0148037081a2fec9a8830d1ae238bc07e80968053003c00b8cd8803b) (ReplayFast.packedGroup 6 0x3c06b808481071b84041408580960582041cdf300f3126406c4071800e012c0088071000e012c01d8f33143e3d52038c5990842206c3fe90091e46319463180f91e91012e010801100e201e40088021000e018c01b804b00e2020c423840b045a450c10d92f703d21934006809b158e1c2c2a2914103320a4432185cf26a6107415481071031020e0318d7a80e3012c0038021002200dc1b68071010609142938a5b08cd020e01b836d00c63fb497b803b1b82369407a8dc680e3018c01b836d069240243ff881d00e2091484a864d1bd101c6031803725ee0bc2025c0210022012c0388079908e102c03c808480e301c4010804b108e102c8a1822d002200dc1b6821b000e4bdc326800d013615148a0818d017e0664148864326a62b12038c007002200840258847081600dc1b6807100763e3403cc84708160482038c007002200840258847081608b401b92f70c9a391c492870b0a8a43c458d404b8042004401b836d000e01c403c8245009600ec01b836d1c4101e601b836d1fda4bdc01d8079289200dc1b681c11ee501e63e08f3080e300dc1b68071048a00eca1a8f3280e300dc1b692f71c8e00ec0e08f3280b7032c0c48183064e49b2025c56f04f9008600380110fa6338c2f680ef028e00442f680ef17ee337200bc0c913c1004600387d30042005c025805b1afa012c0038021002e016c00880170a4e15ea02dc29f1b59012e003802109d61f4c008800f1b36284c77240178fa600440258d7a80231f4c0388083002e01e46be805b1c2a39240088527108e102c0a091ee80f3016c423840b00f1016e423840b01ba3ee200bc08300e21f4c2c1925700b6025470a8d7d1c92050400b40958fa601c4041805b012a01e670a8e6d182a35f460c8078812b00dc20582cf25e60c3407e8e49165a380202dc0831c5200d402d926b1f71016e03880831e1e1f4c6f292f302ca32a402d408380e21f4c0418095108e102c06e8e13025635e204ac84708160374735408380e21f4c0418095016602b428c8a5b1c1204ac6b740b3806e0b3c3f08e1e812b020c0388095015a14640b48a5b01a102b67128e130a4e296a04ac32300e21f4c9798165018e054402d40838aca02b4713407180e200dc97b8fed0106450c0f480fd012a1f04722409582d22cb46fe408380e23fb43e090a51c4901c673a803725ee01c48a1822d001a0f94108804f20ea06642ef91c10522425c42a824b249901c601b92f71c8e3fb471385ff1cd5008667280210a3e0a7c20e4021800e338a00bc9d9002308c40b2400d845a0042003c00d012a01140388017000e020c01b80b3081e275422780e7028a032c2988020816f15bc05b40e7a4961a446b740b38d220772041c00700e2005c0068095008a040c027840f0b320f8c07783dd0b1624344108867289232fc0758d20800f005c0068007012a0114041804f081e16641f183dd0b16284c0b58de2810700ec096401780e200340038095008a14dc00b808302ea103c4ea844f006e02cc0a280cb0043008448640b38b363872041c007001a0254022801702f6110c07785a71a21005e2d5801702e636e4027840f07c60f742c5825911fd01c60068007012a01140078245009e103c2cc83e313aa0f74227858b00e2020c05980370a52039c0aa8d9e81cf091420783e3009e0f742c589d5089e16642118821103a219c40880eb0236071c00940b3812a0034007824501de50ba041c00f1b2e02cc7854071801e09147708083070e110c01b927f00e220740a28811076502560068045000e02540738045023203c45098d7c823303c471c40e7800e003402280951c6a50cc5098dde812b039c04a800f065621ca073c095001e284c6cb4095801e3b8404181191dc901c600794491d950036003800d00e2025407380c3024303bc17c84470c9a153485c40e7812a024406ed14301fa018c06e853101ce0484118814f1afa35ac1e0941d10620eba0a7c887121a0bcc70041219c9203c644983ae81bb450c07e824d01ba3834118852904ae37ca06ec6eb1c2a159429484c0812b0254042c0ef0109030e42383eb045a450c108803700ea4bdc0f48011013641d4034819b2089026e10885c721c502560488e132152206c1cf91c11cd901c60068037012a0db40038071048a026c17c8a5b03c9026e01b836d286a00ec7984071801a025406e9449006e0db4038803725ee026c70f4071806e053c03880c3209d0376006803725ee02541b6800700763dcc0e08f30813750a46fa4095800e025404d858324ae111c2218a4c81a3043c704409b9c4a40243ff881d2152384a04ac58324ae003401b800725ee0254223852908862e342a086e6812b003401b92f7000e025479587e11ef101a61f782bf024a01a4067819b0332063414884e70a16282c15a409583823892048c84707d608b48a18211006e049497b801107ca013c1539075057e066c0cc818d02de188c148838b09cd01c601b92f7188d008640e88110027110c23c400d8076001c006801326b23372009c03b0c02111c5408a3d0ffe0f8c40e927f1a710036003860100e23392003c00d000e004c0108045012235b40ee85991afa01d420584450bb2097a048ca1300ea102c22285d902ea16640788e38810309440ae40218026001c02280210102166428094331995020601d81e11a45)) (q (ReplayFast.packedGroup 6 0x152c248405b87c61884001405180a201f42104051800e108441087cd000600440b68cd7006e2f7470e81bd035900fe000805080230044016c0330fa2001a008c0030c92002600488490022000a003d397000d008695a800e8037192c00140098012000a008d27b19c9001e0038011048a006c01083e3011e000c005802d007e09b402d8ee90a3e094427c8b3680b701f48ed402d8006002c77183531e250086016803f0042016a01fc00300163b2c76c851f06a21072016cf0f10923b5200dc0070022000c93d8cd48023000c00786490006003c93d800b002234846ae8d63006a113401f8d688023000c007927b0022006c01f80a1005900fe001864b001d006e001800f24f6192c00d402d9d06359200dcd5b1abe4cc414c40078006002c003804f081e006c1f183dd00e600b402f927b00e200d401f926b1e1500fe001927b00e200d42c5926b02763b82016c007003601cc207804f07c60f742cb89d508aa116415380030be6065420491c700f201d401b844b005a1bf4057803f1c12286ca0a4079800e103c027801b07c60f742c580730006002c67f8d0d02761924680407380061924007405b8006002c02d40718006002c7658ed901da3b4a02fccff2892341200dc01b0006002c23d927b1c12008402dc8491e2d008670580611c29006e001800f24f6002c6748003001e49ec008828119c90046001800f001349ec66b4007848a000c0078649001e000c93d8009000e3372004c00f000649ec0554007801e000c93d83c319c9000e00192c50011000e00387d31afe0024008805b00364ca400380031cde04c4854401b800e392c07180028023001c00480110c061f4c003800304e600ec6e6853702be0a942cc82e30c0d00460398009000e000c139800f0036024c211881b10321ef43c280790b320084003800302020042010c003000e00847a3401b8036001ca25401b80e601e41f1859900be01c401a840f2606165c4ea8455009e0a9c00d8009000e0654205849302521bd4854845309b9017e0048007000609cc68f80350a6e07b408b401b800e392c004800304e6003c00d8093084620843e6825121d1006e0038e4b00e6002400180790b32017c00d80350226095423790e880bf01cc207807900be01d4004840b09260ffc2ec840f07c64c0c2c58007000642a4410886709be166473f401b800e006c7a14079800e01c44248e7a80bf000c139824900be0f8c4fd4073800e0432010c1331e9900469918fcc8013000c003827302cd000e0038e3b28ae001c004800300b608b4223945313f9002600180071fde339a001c003258a001c71d8003215200ec40d87fd0012001c6738e2b006e00d48a3836d1cf500260038e5880070084a2b80210012001c02d8e1703d2211c205914301fa001ca29807300221d3c70180031ced01ce06180908013008400d800880e3001c715405b800e339a025c03725ed0086003800f1dcd006e003862c8013001c0048d550023001c0e44009800e385c0038fed19cd001e00492c5000d002600380110fa6002412290df2566366c3c0859901de14446cf91c51b210046109800e8013001c34280070022006c00480ef03a9006e00880070012003c8ef801b0b32008439480f28043001c00491df003600ec38280ac803748140034011800e0024007803b258a3b72004d457000f001c00880210096003c038800900e6006c02d83d10b320f8c072826d00f2177c04081111b5a4fd440d839f04de1a0c04192871bc5020e2ef881b0f7a0a5c1cf826f1042219c3e68253224e16f45c381d9016a1204245848902c502069c28d9680f336646e48ddd02225064211883f04a6362c40d8e4726f60e7c11b811d095d01ce00480070096003c01080110036016c2cc80e51b0203941f184a70bb601cc6bd85271b5a206c410839f0f7a1f3443381d904a62e1c96b912704de4e7c05a856d0ac2122c9b8407381ca35b202dc0090fa6077200dc04b0c560026008804b001e001c004801b00b601e40ab807900e616640744079848a16647858fbb1e25016e02d89650e2901ce01d86931f19016e082800f18a2313c07c401b801201c4003804b0042004400d807302ae01cc994805a80e74ca400782450b323bc4789831104a21c540398df30a2a21545a8803e8037008403893290012001c00d813300b70204723401b804201c49948009000e012c0078105003500fe20580788037102c6288c4f1c8e087c38a814304de1454041400980e2001c025802100220214004801b0316001c025800f0012028c21188190076056c7a9401b801e028c21188190f0a026c00780a308462084433803b1eca3d5444383e31d3e154c12c8e471d8e2df42c5801a8013021401d8071000e012c010803700224ca4717803f012a149c0a08c131b5a002440d8823073e1ef43d680b300b60512059c04b00223d6432090d91c7d02560708f5480e3001c025800f004200440388095017e00ec3e980b71b5a206c40c839f018e02e405940c78fa647149e98da8816f001c00880210096003c0388095017e1f4c088803b0cf602dc6e440bf848a03946cb87c11b3102cea168db0812b0084025944680e301c40258011007602546d6881b10320e7c3c2809b26fa02e4056c0cd1e390256025800f002209142cc80951dd2287c76c409b8282273a04ac04b011e) (ReplayFast.packedGroup 6 0x3842003ccdf00074e5c00380110006002c004801301ca33a2009c00700e500460018019000f4e5c0048003000e018c0078011002e00dc2068b57061a039400e9351006209144b28547002628cc32385568027000c031800901ca003c00e8547048a25942238301149500460038063001e0024001800b0026005c01b859f01ca2f7497981ef003600ec29b85050021006e71781491c61005e0098007001214dc00d84231042219c08183e3002d006e06a80068027001c031800f001209140728d0107c650ec4f0400780360094009816d0a8e14dc004802d07c6001c1e0844716e5004e00d8025002600ac0138037007900b601d80071ae900ae003801b004a14dc0b68009007601e41f18cc28027001c00d80250a6e0024001927b0436331c01d890d0bea330c40e802f081e01bc40889d50196113c0094025800e00940078d6c804b006c003800324f6331c015802c8037000c012803f004e006c01b8bdd000e42a441085f71ae5009e0038d70804b00fc00780248013000c0058009004e001c6f68063001e3c5c29b80470d86358a023c009004e000c00580071bda00ec7cd859f1c52011c01a926b1f85009e9cb80090006002c0138051009201f2028c8ad00c601c2024c59f19d1011e031800f00ee000c005803725e607bc02a40278012000c00cc00b000e3602008cf2916623a2a004c009136600240088019004e011c2cf8273001e048c210881b105a208443387cd0ffa1ef43008ce50e960f245d28ba119c200142af85690bc6094c1518b8701b61214a0e8229090646a49294047804e00e400c80090022006c01ec0070a6e108c41087cd103620b400183c11af250745c38d6b013e35ca013c01900120044139800f000617cc0ca800b004e01dc0538037081a0074186854712ca28fc1f293e901160152013c007018100660048019007a167c139803b004e337201ec0190072002400880070006108441087cd00362f745c38d7280330024139800f0006002c00c80770092029c01b81ef25e601541f28ff105aa244200cc009002209cc00380030016108440d88210f7a1f3400c803717ba081c42484fc8033001c0628cca80230024139800f00320042013c0770072003c001800b02960422012c0071ad90046004801104e6003c1228413009e000c2f981950016493c3ed8025006e07bc04340259a1222b467f4011801209cc0078007052a366a004c0090022009429b803d0022001c013805700a1009e0048011004a14dc0b68003004e011c00e840d061a03f402d8e291ece48047b6405b800e000c2f98423103620b43fe82990dda44bc0544025801200949628050804b0094008800700af167c6b8405180223362012c009004a4b140234025804e000c0048011004a05b4005803703de4bcc02a81b2808f00440048d2b28723442013c0110012001c6de94391b4100460038063004e0044028402780060024013822f000e018c29b80510066011c35f87030d2d0146031803f800e000c93d8cba804f000c93d80071fca018c29b842310361ff414c8d6e801305840048026805b001c10a4027800649ec0318007003600469bf8d788013001c0318d6d00060024117864b24f6001c031801b00660044093870328624cc46c1401180c6000c93d8009042208bc00d8039000e00441f2804f057e45ec01381a900ca35cc97c8d6a802300e400880028037001c65d40098012000c93d800700c63f946b782990ffe207483f91db1b062dec6bd4011a182462a003d3970006001c818800301564e5c0038003206210841a88cd9005a006c0198003000e08bc108801102da10849c985030fba20842ae80fd10ce4d5c8b7903f0352192c739807f00ba39aa016c01b011e4ad400d80330006001c117801108421f74023881b10321b8437b80df0f0a04f40b889ce8037108440c87850036157401f93928037004421088190f0a206c3de8003000e08bc93d821126ae45bc0d485e304b2036c4e7822908fe04dc09c830901f6334a008d397002200b40078443003500b600380110057000c8188649045e0844253864b029a1804211881b103a1ff440883c919ca33ac2ae847d21c6032c83a401b81fe382a008c011001e001c00cc00320623352008c01b0056013c0018007045e49ec108864920ea00640658ce1081200446878d0920fe1b3429a86b7104220742a588d113de219c408840f09261c041ff85d9025d0046027800720ea00b4067840f054e0042015c003000e08bc93d803b011e192c32480191a8600ac1f292fe805b000c0039031003633ac0508ce2802341d4001822f042200e42f9819522ae4e9c8bd816f004e008c7ef83a502b20a4415a936e800f004401a800700a2000c005926b1ce10046028807c800f00b404080510022001c038807300fa212402d800700a2020429b842310421f34001803717ba2124008808f0016015c1f1805e80af015c7be405b82da000c005853700b6358a040c007258a001c008805100e2124c001840900e6103c03e8849010201d41ff85d90a6e108c40d87bd0356094411140818006002c047826d04a2358c1f18a0e80fb000c0058e2c80e700ec07b800280e30234001405180220144038835300e501e600186c5147d01ce01a874c80e30144038829b01fd01c60088e1c80a3001c962805080bf05b400185370c8e))) (q (q (ReplayFast.packedGroup 5 0x110c00a861d04b2009200ac015004e00a4253844700ca145c22184a70c9601aa014c16d2232024a013c16d004e01ec0498015001e012c0438029228607a407e808d00ee176c37581c48053003c013804b010e05b403d8093002a00a403c805300fd00a622185db0dd600a401e851706c100a62b785fd23e9009e0b68015001e009c0388093010a120428b84430bb61e441b087fb0dca0ebc041864d0059009ea2b800e804744640034021888e09b43404015811e05b400a80210f3600dc03a800f108e07a400680c3045a450c10883eb07ca013c1538068804305b40478015001e49ec04a401980ee00a40174017869e00c200ac007002a16ac0104015804e001c00a84430066129c30e800f088e005c027907501964ad4a2b83cb0c962004409945500b9005e007821100724ad41f293d928ae2b74026864b0b5207ac5ba85b116ed00560928007004e00e40078211002a103c02782a720ea032c95a94570c9607ac00b8447000601cc12c85e3202e1adc401880116722b944338813050e189431387010e6e2d9200bc22f00720afc83a8211092614fc20493a7002e45ec44d84f70046006200ac00f042200e495a83e528ae430400a822f22f64e9c1e1803e80ab004403b805b00de01b2013c027000e00bc009844300aa405a013d119004d015603388028037024c0038001006e102c03a861d00c2026c0088055264e022c0438bdd00fe178c8cf8429026e050403e940300f20f8c207831700364c0c2cb85f08117047c2058323048200bc0d5919f0fda050402e944f00c90156008808b010e2f7403f80a500a9022e1cb832301161874136816d141a0b9c04e89cc8137018404593ff005d018693d80770cce00ba000c0610056020499480870816211c00882550002464c08f940500ad000620588470022000403b4061813602040088061005d026e93d809a813b04e402b409b812a00aa01ac0352075025612c8077282200ba000c5db212e403c0008bd510a9024e0098027804e0022001c003284502460018284811b000c9e8408b800608ea043c0031c8502160018d4a8107000c6a740818006398a03fc0031e7501f60018f8680f3000c7d4407780063992039c0031f4901c60018d4680df000c60440658006398202fc0031ccd01760018e6880b7000c6024057800637ea02ac0031d7101460018e8c8093000c75e40478006394201fc0031f0100f60018f368077000c79a402f8006388a016c0031a9100ae0018d76804f000c09a402584da284200dc40f09260ffa00cc4b70139005e9d38211045e41d40cc818d02de3f7c148838b26dd004e0018e5e8023000c71940098006) (ReplayFast.packedGroup 4 0x6600a8fed00010056003801500ee1a140084015a8ae001a000c009000a002c000805f0032005400980770c3e020432084b300b9006600a80770c3e02042cc80470086203403282cd00ba0e7408a40158022006400a8fef24f2021c03b81c1005d00660088013002a001403b852d088602c43218081075e200480683950049005600394570021001602f800180521874002808f04da008c03d801904aa008400f80150026000400d93290c8e02441de8a0c8043129c010401f80ee0064047802700f6007c2538001003616ac99480870bb609541cb85c521d24ccc3e487c7028204fc1cf8785101e17ec61491991ffa3b1c441856100821c5c4268592803f009c00c8021088e0954002861d011e000c00f803b02a6021c11b826d15d1008600c8255000a18740478020804f001c002803300a900660088005a232001c00c802901620014012c0870462015a002d27b0a5a110c03b8395105e1ffc1e58259000a009200cc00700323fbc0094025872a123c4194019800e006401380290a5a110c93d802f00ee176c2b791f5004a200c4008511201a11841ca8087046219340244019800e49ec0138443005200b41188087021e0062016c0770a5a110c2ed8025006a0142014c0150011009e047801b00250096107941c802b023c01484a7088e)) (q (ReplayFast.packedGroup 3 0x2cbc00a805f25661de402b85e327aa019200cc7d300010056003800100c6004400a805f00021f4c56f8087002a00dc031800f0006477400c800900ae503c032401980c607ba00ac0010017002c3e940138002018c0078008801b102c1864001800200aa001c001000500160859090800700ac0318013001e0114002800315be001a002d1bd0011000e0228011000a021c004852d072e001c2068b57006e007418680170a8e111c0018b60800b17840434001800a002c03b800d00360002006c019002a0004007804b003e003401083e4803f007c00940218822013c153822d0422098404b401f8886016200dc643001d) (q (ReplayFast.packedGroup 2 0x16006802f000a167c000400d800605b4000800b00c60014979800d006e102c2698089002e0c8c0dc800b04fe00040c08319268e0262002c00b087e0014003400b8002002c00080630022017c00c805d002a02f4009401980021f4c0018019002a0004031800f040a021c00483970176017a00cc0030032) (ReplayFast.packedGroup 1 0x2000c0044001801e018c000400380064dd40054003800a021c00180d3000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29235 : (runProg 6 (evenMask 217) (s29235,get4 s29235 0) p29235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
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
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h34 h36 h38 h39 h44 h68 h72 h74 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s29235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1002,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1002,Z1002⟩,⟨(R u101 Z1901 101),(R (R Z6190 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2780 120),(R (R Z7184 u10 10) u74 74),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3866,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u120 Z1231 120),Z5039,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z2278 37),Z6577,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),(R (R Z7291 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z674,Z4204,Z674,Z674⟩,⟨(R u91 Z1428 91),(R Z5462 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,Z6934,Z2418,Z2418⟩,⟨Z3203,(R Z7466 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R Z798 u8 8),(R Z4584 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1586 91),(R Z5774 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2589,(R (R Z7051 u10 10) u74 74),Z2589,Z2589⟩,⟨Z3378,(R Z7770 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4831 u8 8) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R Z6223 u10 10) u74 74),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨Z2824,(R (R Z7206 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨Z352,(R (R Z3980 u8 8) u72 72),Z352,Z352⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5136,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6623 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),Z7339,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z707,(R Z4314 u22 22),Z707,Z707⟩,⟨(R Z1499 u85 85),(R Z5506 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2441 44),Z6957,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3258,Z7506,Z3258,Z3258⟩⟩,⟨⟨(R Z824 u72 72),Z4726,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1629,(R (R Z6033 u10 10) u74 74),Z1629,Z1629⟩,⟨Z2639,Z7083,Z2639,Z2639⟩,⟨Z3452,(R Z7805 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u85 85),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6294,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u120 Z2890 120),(R (R Z7239 u10 10) u74 74),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4014 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z5201,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z6889,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3102 u108 108),Z7385,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z733,Z4428,Z733,Z733⟩,⟨Z1532,Z5600,Z1532,Z1532⟩,⟨Z2471,Z7007,Z2471,Z2471⟩,⟨(R Z3285 u56 56),Z7552,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4761 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1658,Z6080,Z1658,Z1658⟩,⟨(R u120 Z2680 120),Z7119,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3522,Z7837,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3818,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1183,(R (R Z4887 u8 8) u72 72),Z1183,Z1183⟩,⟨(R Z2221 u108 108),Z6378,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2933 121),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4080,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1396 27),(R Z5377 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,(R (R Z6911 u10 10) u74 74),Z2382,Z2382⟩,⟨Z3158,Z7428,Z3158,Z3158⟩⟩,⟨⟨Z770,Z4532,Z770,Z770⟩,⟨Z1549,Z5718,Z1549,Z1549⟩,⟨(R u34 Z2547 34),Z7031,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨(R u120 Z3307 120),(R Z7664 u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z935,(R (R (R Z4784 u8 8) u22 22) u72 72),Z935,Z935⟩,⟨Z1817,Z6114,Z1817,Z1817⟩,⟨(R u37 Z2714 37),Z7160,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1018 68),(R (R Z4813 u8 8) u72 72),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1939 101),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2790 120),(R (R Z7188 u10 10) u74 74),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1238,Z5085,Z1238,Z1238⟩,⟨(R u37 Z2287 37),Z6584,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),Z7309,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z681,Z4220,Z681,Z681⟩,⟨Z1447,(R (R Z5467 u22 22) u36 36),Z1447,Z1447⟩,⟨Z2429,Z6942,Z2429,Z2429⟩,⟨Z3207,Z7476,Z3207,Z3207⟩⟩,⟨⟨(R Z802 u8 8),Z4648,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),Z5790,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),(R Z7060 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3385,(R Z7774 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4842 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2064,(R (R Z6228 u10 10) u74 74),Z2064,Z2064⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R Z7211 u10 10) u74 74),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1330 u10 10),Z5147,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2333,Z6654,Z2333,Z2333⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7351,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z717,(R (R Z4330 u22 22) u36 36),Z717,Z717⟩,⟨Z1504,Z5521,Z1504,Z1504⟩,⟨(R u44 Z2446 44),Z6977,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3263,Z7513,Z3263,Z3263⟩⟩,⟨⟨Z830,(R (R Z4734 u8 8) u72 72),Z830,Z830⟩,⟨Z1643,Z6042,Z1643,Z1643⟩,⟨Z2645,Z7089,Z2645,Z2645⟩,⟨Z3470,(R Z7809 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1147,(R (R Z4868 u8 8) u72 72),Z1147,Z1147⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6316,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2898 120),(R (R Z7244 u10 10) u74 74),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z560,(R (R Z4022 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1383 91),(R Z5221 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,Z6896,Z2362,Z2362⟩,⟨(R u57 Z3117 57),Z7394,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z751,Z4464,Z751,Z751⟩,⟨Z1537,Z5650,Z1537,Z1537⟩,⟨(R Z2485 u104 104),(R Z7012 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u120 Z3292 120),Z7559,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z918,(R (R Z4767 u8 8) u72 72),Z918,Z918⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6086,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u120 Z2686 120),Z7140,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3546,Z7843,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3825,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4901 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2227 44),Z6398,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2937 121),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,⟨(R u27 Z1400 27),(R Z5422 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,(R (R Z6915 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3174,Z7432,Z3174,Z3174⟩⟩,⟨⟨Z774,Z4546,Z774,Z774⟩,⟨(R u27 Z1554 27),Z5730,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2555 34),Z7036,(R u34 Z2555 34),(R u34 Z2555 34)⟩,⟨Z3313,Z7675,Z3313,Z3313⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4792 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z6146,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R u101 Z2732 101),Z7166,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1027 68),(R (R Z4817 u8 8) u72 72),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1996 101),(R (R Z6211 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2794 120),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3881,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1248 u72 72),(R Z5093 u22 22),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2296 37),(R Z6606 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),Z7315,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z691,Z4250,Z691,Z691⟩,⟨Z1470,(R (R Z5472 u22 22) u36 36),Z1470,Z1470⟩,⟨Z2433,Z6947,Z2433,Z2433⟩,⟨Z3211,Z7480,Z3211,Z3211⟩⟩,⟨⟨Z807,Z4666,Z807,Z807⟩,⟨Z1608,Z5801,Z1608,Z1608⟩,⟨Z2616,Z7068,Z2616,Z2616⟩,⟨Z3403,Z7784,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1135,Z1135⟩,⟨(R u121 Z2093 121),Z6258,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2838 120),(R (R Z7229 u10 10) u74 74),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z512,(R (R Z3998 u8 8) u72 72),Z512,Z512⟩,⟨Z1351,(R Z5152 u36 36),Z1351,Z1351⟩,⟨Z2341,Z6678,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7368,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z721,(R Z4362 u22 22),Z721,Z721⟩,⟨Z1512,Z5535,Z1512,Z1512⟩,⟨Z2450,Z6983,Z2450,Z2450⟩,⟨Z3268,Z7533,Z3268,Z3268⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1648,Z6054,Z1648,Z1648⟩,⟨Z2656,Z7093,Z2656,Z2656⟩,⟨Z3495,(R Z7813 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3792,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1151 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2175 44),Z6331,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z4038 u8 8) u72 72),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1388 91),Z5265,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z6900,Z2371,Z2371⟩,⟨(R u121 Z3137 121),(R Z7403 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z755,Z4508,Z755,Z755⟩,⟨Z1541,Z5660,Z1541,Z1541⟩,⟨(R u121 Z2516 121),Z7022,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3298 120),(R Z7652 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z924,(R (R (R Z4774 u8 8) u36 36) u72 72),Z924,Z924⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u120 Z2691 120),Z7144,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3563⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3839,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R Z1200 u85 85),Z4991,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2235 44),(R Z6464 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2941 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z657,Z4148,Z657,Z657⟩,⟨Z1420,(R (R Z5433 u22 22) u36 36),Z1420,Z1420⟩,⟨(R Z2403 u39 39),Z6920,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3192,Z7442,Z3192,Z3192⟩⟩,⟨⟨Z780,(R Z4556 u36 36),Z780,Z780⟩,⟨(R u27 Z1565 27),Z5750,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 Z2561 34),(R (R Z7041 u10 10) u74 74),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3322,Z7683,Z3322,Z3322⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4797 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R (R Z6170 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2748 u85 85),Z7170,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1032 68),(R (R Z4824 u8 8) u72 72),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z2000 101),(R (R Z6219 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2799,(R (R Z7200 u10 10) u74 74),Z2799,Z2799⟩⟩,⟨⟨(R Z347 u72 72),Z3891,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5124,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),(R Z6614 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),Z7334,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z700,(R Z4276 u36 36),Z700,Z700⟩,⟨(R Z1494 u85 85),(R Z5491 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2437,Z6953,Z2437,Z2437⟩,⟨Z3245,Z7486,Z3245,Z3245⟩⟩,⟨⟨Z815,Z4700,Z815,Z815⟩,⟨Z1621,Z5850,Z1621,Z1621⟩,⟨Z2626,Z7077,Z2626,Z2626⟩,⟨Z3445,Z7790,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3752,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1139,(R (R Z4857 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u121 Z2106 121),Z6274,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,(R (R Z7234 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4006 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1357 u74 74),Z5180,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2350 u38 38),Z6708,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3074,(R Z7374 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z726,Z4380,Z726,Z726⟩,⟨(R Z1521 u22 22),Z5556,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u44 Z2454 44),Z7003,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3276,(R Z7542 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z883,(R (R Z4757 u8 8) u72 72),Z883,Z883⟩,⟨Z1654,Z6067,Z1654,Z1654⟩,⟨(R (R Z2673 u36 36) u56 56),Z7112,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3515,Z7833,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1164 21),(R (R Z4882 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2214,Z6365,Z2214,Z2214⟩,⟨(R u57 Z2929 57),(R (R Z7262 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z628,(R (R Z4046 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1392 91),(R Z5320 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2378,(R (R Z6905 u10 10) u74 74),Z2378,Z2378⟩,⟨(R u121 Z3144 121),Z7409,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z760,Z4520,Z760,Z760⟩,⟨Z1545,Z5691,Z1545,Z1545⟩,⟨(R u121 Z2532 121),Z7026,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3303,Z7658,Z3303,Z3303⟩⟩,⟨⟨Z931,(R (R Z4778 u8 8) u72 72),Z931,Z931⟩,⟨Z1799,Z6098,Z1799,Z1799⟩,⟨Z2700,(R Z7150 u104 104),Z2700,Z2700⟩,Z3570⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3859,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z5023,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6510,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2945 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z669,Z4160,Z669,Z669⟩,⟨(R u91 Z1424 91),(R Z5452 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,Z6928,Z2411,Z2411⟩,⟨Z3199,Z7459,Z3199,Z3199⟩⟩,⟨⟨Z787,(R Z4572 u36 36),Z787,Z787⟩,⟨(R u27 Z1572 27),(R Z5759 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2580,(R (R Z7047 u10 10) u74 74),Z2580,Z2580⟩,⟨Z3372,Z7719,Z3372,Z3372⟩⟩,⟨⟨Z985,(R (R (R Z4802 u8 8) u22 22) u72 72),Z985,Z985⟩,⟨(R u101 Z1896 101),(R (R Z6178 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7177 u10 10) u74 74),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1011,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1011,Z1011⟩,⟨(R u101 Z1902 101),(R (R Z6198 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2781 120),(R (R Z7185 u10 10) u74 74),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3868,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1232,(R Z5078 u36 36),Z1232,Z1232⟩,⟨(R u37 Z2281 37),Z6578,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),Z7296,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z675,Z4210,Z675,Z675⟩,⟨(R u91 Z1429 91),(R Z5463 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,(R Z6938 u104 104),Z2420,Z2420⟩,⟨Z3204,(R Z7467 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R Z799 u8 8),Z4592,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),(R Z5776 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),(R (R Z7052 u10 10) u74 74),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3380,(R Z7771 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4836 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z6224 u10 10) u74 74),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R (R Z2827 u39 39) u56 56),(R (R (R Z7207 u10 10) u74 74) u104 104),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨Z406,(R (R Z3982 u8 8) u72 72),Z406,Z406⟩,⟨Z1307,(R Z5138 u36 36),Z1307,Z1307⟩,⟨(R u101 Z2322 101),(R Z6624 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,Z7340,Z2998,Z2998⟩⟩,⟨⟨Z711,(R Z4320 u22 22),Z711,Z711⟩,⟨Z1500,(R Z5507 u22 22),Z1500,Z1500⟩,⟨(R u44 Z2442 44),Z6973,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3259,Z7507,Z3259,Z3259⟩⟩,⟨⟨(R Z827 u72 72),Z4728,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1635,(R (R Z6034 u10 10) u74 74),Z1635,Z1635⟩,⟨Z2641,Z7084,Z2641,Z2641⟩,⟨Z3456,(R Z7806 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1144 u85 85),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6295,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u120 Z2892 120),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4016 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R Z5210 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,Z6892,Z2356,Z2356⟩,⟨(R Z3103 u108 108),Z7387,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z738,(R Z4432 u36 36),Z738,Z738⟩,⟨Z1533,Z5601,Z1533,Z1533⟩,⟨Z2477,Z7008,Z2477,Z2477⟩,⟨(R Z3288 u56 56),Z7554,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z910,(R (R Z4762 u8 8) u72 72),Z910,Z910⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6082,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2683,Z7124,Z2683,Z2683⟩,⟨Z3524,Z7838,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3820,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1184,(R (R Z4888 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2222,Z6381,Z2222,Z2222⟩,⟨(R u121 Z2934 121),(R (R (R Z7268 u10 10) u74 74) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4084 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1397 27),(R Z5379 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2386,(R (R Z6912 u10 10) u74 74),Z2386,Z2386⟩,⟨Z3167,Z7429,Z3167,Z3167⟩⟩,⟨⟨Z771,Z4536,Z771,Z771⟩,⟨Z1550,Z5719,Z1550,Z1550⟩,⟨(R u34 Z2551 34),Z7032,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨(R u120 Z3308 120),(R Z7665 u104 104),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z936,(R (R Z4785 u8 8) u72 72),Z936,Z936⟩,⟨(R u68 Z1854 68),Z6126,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7161,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1021 68),(R (R Z4814 u8 8) u72 72),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1940 101),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2791 120),(R (R Z7190 u10 10) u74 74),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3876,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 Z1240 120),(R Z5088 u22 22),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z2290 37),Z6588,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),Z7311,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z685,Z4226,Z685,Z685⟩,⟨(R u21 Z1455 21),(R (R Z5468 u22 22) u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2430,Z6943,Z2430,Z2430⟩,⟨Z3208,Z7477,Z3208,Z3208⟩⟩,⟨⟨(R Z803 u8 8),Z4652,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z5793,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z7063,Z2594,Z2594⟩,⟨Z3386,(R Z7775 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3742,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1132,(R (R Z4843 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u57 Z2067 57),(R (R Z6230 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2834 120),(R (R Z7212 u10 10) u74 74),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1331 u10 10),(R Z5148 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2335,Z6656,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7362 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4336 u22 22),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1506,Z5530,Z1506,Z1506⟩,⟨(R u44 Z2447 44),Z6978,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3264,Z7516,Z3264,Z3264⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4745 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1644,Z6045,Z1644,Z1644⟩,⟨Z2647,Z7090,Z2647,Z2647⟩,⟨Z3472,(R Z7810 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1148,(R (R Z4869 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2168 u74 74) u98 98),Z6325,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u120 Z2900 120),(R (R Z7245 u10 10) u74 74),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z565,(R (R Z4024 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1384 91),Z5247,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,Z6897,Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z7399,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z752,Z4468,Z752,Z752⟩,⟨Z1538,Z5654,Z1538,Z1538⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7013 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3294,Z7560,Z3294,Z3294⟩⟩,⟨⟨Z920,(R (R Z4768 u8 8) u72 72),Z920,Z920⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6087,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2687,Z7141,Z2687,Z2687⟩,⟨Z3547,Z7844,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3830,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1196 u85 85),(R (R Z4902 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2229 44),Z6450,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2938 121),(R (R Z7278 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z648,(R Z4130 u22 22),Z648,Z648⟩,⟨(R u27 Z1401 27),(R Z5425 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2394,(R (R Z6916 u10 10) u74 74),Z2394,Z2394⟩,⟨Z3178,Z7435,Z3178,Z3178⟩⟩,⟨⟨Z775,Z4548,Z775,Z775⟩,⟨(R u27 Z1558 27),Z5735,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2557 34),(R (R Z7037 u10 10) u74 74),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3317,Z7676,Z3317,Z3317⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4793 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),Z6158,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z7167,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,(R (R Z4818 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1997 101),(R (R Z6214 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2795 120),(R (R Z7196 u10 10) u74 74),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3882,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5100 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),(R Z6608 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),Z7317,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4252,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1476,(R Z5481 u22 22),Z1476,Z1476⟩,⟨Z2434,Z6948,Z2434,Z2434⟩,⟨Z3219,Z7481,Z3219,Z3219⟩⟩,⟨⟨Z809,Z4668,Z809,Z809⟩,⟨Z1615,Z5805,Z1615,Z1615⟩,⟨Z2618,Z7071,Z2618,Z2618⟩,⟨Z3425,Z7785,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3747,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1136,(R (R Z4852 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u121 Z2096 121),(R Z6262 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2839 120),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4000 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1354 u74 74),(R Z5154 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2342,Z6680,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7371 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4366 u22 22),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1513,Z5540,Z1513,Z1513⟩,⟨Z2451,Z6986,Z2451,Z2451⟩,⟨Z3270,Z7534,Z3270,Z3270⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4754 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,Z6058,Z1649,Z1649⟩,⟨Z2662,Z7094,Z2662,Z2662⟩,⟨Z3508,(R Z7815 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1152 21),(R (R Z4876 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2179 44),Z6338,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7259 u10 10) u74 74),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4040 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),(R Z5274 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,(R (R Z6901 u10 10) u74 74),Z2374,Z2374⟩,⟨(R u121 Z3138 121),Z7405,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z757,Z4512,Z757,Z757⟩,⟨Z1542,Z5674,Z1542,Z1542⟩,⟨(R u121 Z2523 121),Z7023,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3299 120),Z7654,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z926,(R (R Z4775 u8 8) u72 72),Z926,Z926⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z6093,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u120 Z2692 120),(R Z7147 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3564⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3841,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1201,Z5010,Z1201,Z1201⟩,⟨(R u44 Z2236 44),Z6470,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2942 121),(R (R Z7282 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z665,(R Z4150 u36 36),Z665,Z665⟩,⟨(R u91 Z1421 91),(R Z5441 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2404 u39 39),(R Z6924 u104 104),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3193,(R Z7453 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z781,(R Z4560 u36 36),Z781,Z781⟩,⟨(R u27 Z1566 27),(R Z5754 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2563,(R (R Z7042 u10 10) u74 74),Z2563,Z2563⟩,⟨Z3326,Z7699,Z3326,Z3326⟩⟩,⟨⟨(R u91 Z979 91),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1893 101),(R (R Z6171 u10 10) u74 74),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2753,(R (R Z7173 u10 10) u74 74),Z2753,Z2753⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1034 68),(R (R Z4825 u8 8) u72 72),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z2009 u104 104),(R (R Z6220 u10 10) u74 74),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2804,(R (R Z7201 u10 10) u74 74),Z2804,Z2804⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3974 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5125,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6616 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),(R Z7335 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z701,Z4288,Z701,Z701⟩,⟨(R Z1495 u85 85),(R Z5492 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,Z6954,Z2438,Z2438⟩,⟨Z3247,Z7487,Z3247,Z3247⟩⟩,⟨⟨Z816,Z4704,Z816,Z816⟩,⟨Z1622,Z5851,Z1622,Z1622⟩,⟨Z2627,Z7078,Z2627,Z2627⟩,⟨Z3446,Z7792,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z4858 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u121 Z2109 121),Z6276,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2886 120),(R (R Z7235 u10 10) u74 74),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4008 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1358 u74 74),Z5184,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2351 u38 38),(R (R Z6884 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3099 u108 108),(R Z7375 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z728,(R Z4384 u36 36),Z728,Z728⟩,⟨Z1527,Z5591,Z1527,Z1527⟩,⟨Z2455,Z7004,Z2455,Z2455⟩,⟨Z3277,(R Z7543 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z887,(R (R (R Z4758 u8 8) u36 36) u72 72),Z887,Z887⟩,⟨Z1655,Z6068,Z1655,Z1655⟩,⟨(R u120 Z2674 120),Z7113,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3517,Z7834,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3814,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1180,(R (R Z4883 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z2217 u108 108),Z6366,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z7263 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z634,(R (R Z4048 u8 8) u72 72),Z634,Z634⟩,⟨(R u91 Z1393 91),Z5354,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2379,(R (R Z6906 u10 10) u74 74),Z2379,Z2379⟩,⟨(R u121 Z3149 121),Z7410,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z761,Z4524,Z761,Z761⟩,⟨Z1546,Z5705,Z1546,Z1546⟩,⟨Z2537,Z7027,Z2537,Z2537⟩,⟨(R u120 Z3304 120),(R Z7661 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z932,(R (R Z4781 u8 8) u72 72),Z932,Z932⟩,⟨Z1813,(R (R Z6102 u10 10) u74 74),Z1813,Z1813⟩,⟨(R u37 Z2703 37),(R Z7151 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩⟩,⟨⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z5026,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6514,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2946,(R (R Z7287 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z670,Z4162,Z670,Z670⟩,⟨(R u91 Z1425 91),(R (R Z5454 u22 22) u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,Z6929,Z2414,Z2414⟩,⟨Z3200,Z7460,Z3200,Z3200⟩⟩,⟨⟨Z789,(R Z4578 u36 36),Z789,Z789⟩,⟨(R u91 Z1580 91),(R Z5762 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2582,(R (R Z7048 u10 10) u74 74),Z2582,Z2582⟩,⟨Z3373,Z7724,Z3373,Z3373⟩⟩,⟨⟨Z989,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z989,Z989⟩,⟨(R u101 Z1897 101),(R (R Z6180 u10 10) u74 74),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z7180 u10 10) u74 74) u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1013 u4 4),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1903 101),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2783 120),(R (R Z7186 u10 10) u74 74),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3873,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 Z1234 120),Z5082,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z2284 37),Z6579,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),(R Z7299 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z679,Z4212,Z679,Z679⟩,⟨(R u91 Z1430 91),(R (R Z5464 u22 22) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,Z6940,Z2421,Z2421⟩,⟨Z3205,Z7474,Z3205,Z3205⟩⟩,⟨⟨Z800,Z4616,Z800,Z800⟩,⟨(R u91 Z1591 91),(R Z5780 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),Z7054,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3382,(R Z7772 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4838 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R Z6225 u10 10) u74 74),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56)⟩,⟨(R (R Z2829 u39 39) u56 56),(R (R Z7209 u10 10) u74 74),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3984 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1318,Z5145,Z1318,Z1318⟩,⟨Z2325,(R Z6626 u104 104),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7341,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z712,(R Z4322 u22 22),Z712,Z712⟩,⟨Z1501,(R Z5508 u22 22),Z1501,Z1501⟩,⟨Z2443,(R Z6974 u104 104),Z2443,Z2443⟩,⟨Z3260,Z7509,Z3260,Z3260⟩⟩,⟨⟨(R Z828 u72 72),Z4730,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1640,(R (R Z6035 u10 10) u74 74),Z1640,Z1640⟩,⟨Z2642,Z7086,Z2642,Z2642⟩,⟨Z3465,(R Z7807 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3776,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u85 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6306,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2894 120),(R (R Z7242 u10 10) u74 74),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4018 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z5214 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R Z6893 u104 104),Z2358,Z2358⟩,⟨(R u57 Z3106 57),Z7388,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z739,Z4436,Z739,Z739⟩,⟨Z1534,Z5619,Z1534,Z1534⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7010 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3289 u56 56),Z7555,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z911,(R (R Z4765 u8 8) u72 72),Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6084,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2684 120),(R Z7137 u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3525,Z7839,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3823,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1193,(R (R Z4889 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u44 Z2224 44),Z6383,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2935 121),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4088,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1398 27),Z5387,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,(R (R Z6913 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3172,Z7430,Z3172,Z3172⟩⟩,⟨⟨Z772,Z4542,Z772,Z772⟩,⟨Z1551,Z5722,Z1551,Z1551⟩,⟨(R u34 Z2553 34),Z7033,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3309,Z7673,Z3309,Z3309⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4788 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6134,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7163,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3651,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u68 Z1025 68),(R (R Z4815 u8 8) u72 72),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1941 101),(R (R Z6209 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2792 120),(R (R Z7191 u10 10) u74 74),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨(R u120 Z1242 120),(R Z5089 u22 22),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z2291 37),Z6590,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),(R Z7312 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z686,Z4242,Z686,Z686⟩,⟨(R u21 Z1461 21),(R (R Z5470 u22 22) u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2431,Z6944,Z2431,Z2431⟩,⟨Z3209,Z7478,Z3209,Z3209⟩⟩,⟨⟨Z804,Z4662,Z804,Z804⟩,⟨(R u91 Z1598 91),Z5796,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z7064,Z2600,Z2600⟩,⟨Z3388,Z7782,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3743,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,(R (R Z4846 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u57 Z2070 57),Z6238,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2836 120),(R (R Z7213 u10 10) u74 74),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3994 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R Z5149 u36 36),Z1344,Z1344⟩,⟨Z2336,Z6664,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7364,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4344 u22 22),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1507,Z5533,Z1507,Z1507⟩,⟨(R u44 Z2448 44),Z6979,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3265,Z7520,Z3265,Z3265⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4751 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1646,Z6046,Z1646,Z1646⟩,⟨Z2649,Z7091,Z2649,Z2649⟩,⟨Z3475,(R Z7811 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 Z1149 21),(R (R Z4870 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6327,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2903 120),(R (R Z7246 u10 10) u74 74),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4028 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1385 91),Z5252,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,Z6898,Z2368,Z2368⟩,⟨(R u121 Z3132 121),Z7400,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z753,Z4472,Z753,Z753⟩,⟨Z1539,Z5655,Z1539,Z1539⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7014 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u120 Z3295 120),Z7564,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z921,(R (R Z4770 u8 8) u72 72),Z921,Z921⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6089,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2688,Z7142,Z2688,Z2688⟩,⟨Z3550,Z7846,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3833,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1197 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2230 44),Z6460,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2939 121),(R (R Z7279 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z650,(R Z4132 u22 22),Z650,Z650⟩,⟨(R u27 Z1403 27),(R Z5431 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2398,Z6917,Z2398,Z2398⟩,⟨Z3180,Z7438,Z3180,Z3180⟩⟩,⟨⟨Z777,Z4550,Z777,Z777⟩,⟨(R u27 Z1560 27),Z5736,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u34 Z2558 34),(R (R Z7038 u10 10) u74 74),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3319,Z7678,Z3319,Z3319⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4794 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),Z6166,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),Z7168,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1029 68),(R (R Z4819 u8 8) u72 72),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1998 101),(R (R Z6217 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2796,(R (R Z7198 u10 10) u74 74),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3883,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5115,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),(R Z6610 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),Z7318,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4256 u22 22),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1477,(R Z5487 u22 22),Z1477,Z1477⟩,⟨Z2435,Z6950,Z2435,Z2435⟩,⟨Z3233,Z7482,Z3233,Z3233⟩⟩,⟨⟨Z810,Z4672,Z810,Z810⟩,⟨Z1618,Z5820,Z1618,Z1618⟩,⟨Z2621,(R Z7074 u104 104),Z2621,Z2621⟩,⟨Z3441,Z7786,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3749,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1137,(R (R Z4853 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u121 Z2100 121),Z6270,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2840 120),(R (R Z7232 u10 10) u74 74),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4002 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1355,(R Z5155 u36 36),Z1355,Z1355⟩,⟨Z2345,Z6688,Z2345,Z2345⟩,⟨Z3052,(R Z7372 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u74 74),(R Z4368 u22 22),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1516,(R Z5542 u36 36),Z1516,Z1516⟩,⟨(R u44 Z2452 44),Z6988,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3271,(R Z7540 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4755 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1651,Z6065,Z1651,Z1651⟩,⟨(R (R Z2668 u36 36) u56 56),Z7109,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3509,(R Z7816 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R (R Z4877 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2207,Z6346,Z2207,Z2207⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7260 u10 10) u74 74),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z618,(R (R Z4042 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1390 91),Z5282,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,(R (R Z6902 u10 10) u74 74),Z2376,Z2376⟩,⟨(R u121 Z3142 121),Z7406,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z758,(R Z4514 u36 36),Z758,Z758⟩,⟨Z1543,Z5677,Z1543,Z1543⟩,⟨(R u121 Z2525 121),Z7024,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3301 120),Z7655,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z929,(R (R Z4776 u8 8) u72 72),Z929,Z929⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6094,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨Z2693,(R Z7148 u104 104),Z2693,Z2693⟩,Z3566⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3854,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1206,Z5021,Z1206,Z1206⟩,⟨(R u44 Z2239 44),Z6474,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2943 121),(R (R Z7283 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,(R Z4152 u36 36),Z666,Z666⟩,⟨(R u91 Z1422 91),(R Z5443 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2406 u39 39),Z6926,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3194,Z7457,Z3194,Z3194⟩⟩,⟨⟨Z783,(R Z4564 u36 36),Z783,Z783⟩,⟨(R u27 Z1570 27),(R Z5756 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2571,(R (R Z7044 u10 10) u74 74),Z2571,Z2571⟩,⟨Z3339,Z7701,Z3339,Z3339⟩⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),(R (R Z6174 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2758,(R (R Z7174 u10 10) u74 74),Z2758,Z2758⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1035 68),(R (R Z4826 u8 8) u72 72),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R Z6221 u10 10) u74 74),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨Z2806,(R (R Z7203 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3976 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5127,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6618 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),Z7337,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z705,Z4304,Z705,Z705⟩,⟨Z1496,(R Z5493 u22 22),Z1496,Z1496⟩,⟨Z2439,Z6955,Z2439,Z2439⟩,⟨Z3251,Z7503,Z3251,Z3251⟩⟩,⟨⟨Z819,Z4722,Z819,Z819⟩,⟨Z1626,Z5852,Z1626,Z1626⟩,⟨Z2630,Z7079,Z2630,Z2630⟩,⟨Z3447,(R Z7803 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨Z1141,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1141,Z1141⟩,⟨Z2112,Z6282,Z2112,Z2112⟩,⟨(R u120 Z2887 120),(R (R Z7236 u10 10) u74 74),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z5196,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z6886,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3100,(R Z7376 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z729,Z4412,Z729,Z729⟩,⟨Z1530,Z5596,Z1530,Z1530⟩,⟨Z2464,Z7005,Z2464,Z2464⟩,⟨Z3280,(R Z7544 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z898,(R (R Z4759 u8 8) u72 72),Z898,Z898⟩,⟨Z1656,(R Z6070 u104 104),Z1656,Z1656⟩,⟨(R u120 Z2678 120),Z7114,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3519,Z7835,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3816,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1181,(R (R Z4884 u8 8) u72 72),Z1181,Z1181⟩,⟨(R Z2219 u108 108),(R Z6370 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7264 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4052,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1394,(R Z5373 u36 36),Z1394,Z1394⟩,⟨Z2380,(R (R Z6908 u10 10) u74 74),Z2380,Z2380⟩,⟨(R u121 Z3150 121),Z7425,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z765,Z4526,Z765,Z765⟩,⟨Z1547,(R Z5709 u36 36),Z1547,Z1547⟩,⟨Z2541,Z7029,Z2541,Z2541⟩,⟨(R u120 Z3305 120),(R Z7662 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z933,(R (R Z4782 u8 8) u72 72),Z933,Z933⟩,⟨Z1814,Z6106,Z1814,Z1814⟩,⟨(R u37 Z2708 37),Z7158,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3574⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3861,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z5029,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6570 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2947 57),(R (R Z7289 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4178,Z671,Z671⟩,⟨(R u91 Z1426 91),(R Z5457 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,Z6931,Z2415,Z2415⟩,⟨Z3201,(R Z7462 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z793,(R Z4580 u36 36),Z793,Z793⟩,⟨(R u91 Z1584 91),(R Z5768 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,(R (R Z7049 u10 10) u74 74),Z2585,Z2585⟩,⟨Z3375,Z7728,Z3375,Z3375⟩⟩,⟨⟨Z996,(R (R (R Z4804 u8 8) u22 22) u72 72),Z996,Z996⟩,⟨(R u101 Z1898 101),(R (R Z6186 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7182 u10 10) u74 74),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1014 u4 4),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1904 101),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2784,(R (R Z7187 u10 10) u74 74),Z2784,Z2784⟩⟩,⟨⟨(R Z295 u72 72),Z3874,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u120 Z1236 120),Z5083,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z2285 37),Z6580,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z7308,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,(R Z4216 u36 36),Z680,Z680⟩,⟨Z1446,(R (R Z5466 u22 22) u36 36),Z1446,Z1446⟩,⟨Z2427,Z6941,Z2427,Z2427⟩,⟨Z3206,Z7475,Z3206,Z3206⟩⟩,⟨⟨(R Z801 u8 8),Z4644,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z5789,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),Z7056,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3384,(R Z7773 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z4840 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6226 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7210 u10 10) u74 74),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z3988 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1329,Z5146,Z1329,Z1329⟩,⟨Z2329,(R Z6628 u104 104),Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7344,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z713,(R Z4326 u22 22),Z713,Z713⟩,⟨Z1503,Z5519,Z1503,Z1503⟩,⟨Z2444,Z6976,Z2444,Z2444⟩,⟨Z3262,Z7510,Z3262,Z3262⟩⟩,⟨⟨(R Z829 u72 72),Z4732,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1642,(R (R Z6036 u10 10) u74 74),Z1642,Z1642⟩,⟨Z2644,(R Z7087 u104 104),Z2644,Z2644⟩,⟨Z3469,(R Z7808 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1146 u85 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6314,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2896 120),(R (R Z7243 u10 10) u74 74),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4020 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R Z5215 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2359,Z6895,Z2359,Z2359⟩,⟨(R u57 Z3112 57),Z7389,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z747,Z4444,Z747,Z747⟩,⟨Z1535,Z5636,Z1535,Z1535⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7011 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3290 u56 56),Z7558,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z914,(R (R Z4766 u8 8) u72 72),Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6085,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2685 120),Z7139,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3545,Z7840,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3824,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1194,(R (R Z4891 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u44 Z2226 44),Z6390,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2936 121),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z645,Z4114,Z645,Z645⟩,⟨(R u27 Z1399 27),(R (R Z5421 u22 22) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,(R (R Z6914 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3173,Z7431,Z3173,Z3173⟩⟩,⟨⟨Z773,Z4544,Z773,Z773⟩,⟨Z1552,Z5723,Z1552,Z1552⟩,⟨Z2554,Z7034,Z2554,Z2554⟩,⟨(R u120 Z3310 120),Z7674,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4791 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R Z6138 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),Z7165,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1026,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1995 101),(R (R Z6210 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2793 120),(R (R Z7193 u10 10) u74 74),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R u120 Z1245 120),(R Z5090 u22 22),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z2294 37),Z6598,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2973 121),Z7314,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z687,Z4246,Z687,Z687⟩,⟨(R u21 Z1467 21),(R (R Z5471 u22 22) u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2432,Z6945,Z2432,Z2432⟩,⟨Z3210,Z7479,Z3210,Z3210⟩⟩,⟨⟨Z806,Z4664,Z806,Z806⟩,⟨Z1606,Z5799,Z1606,Z1606⟩,⟨Z2606,Z7067,Z2606,Z2606⟩,⟨Z3390,Z7783,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3745,Z35,Z35⟩,⟨Z1134,(R (R Z4847 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u57 Z2076 57),Z6246,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2837 120),(R (R Z7227 u10 10) u74 74),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z3996 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1346,(R Z5150 u36 36),Z1346,Z1346⟩,⟨Z2339,Z6670,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7366,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4348 u22 22),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1510,Z5534,Z1510,Z1510⟩,⟨Z2449,Z6980,Z2449,Z2449⟩,⟨Z3267,(R Z7531 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4752 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1647,Z6047,Z1647,Z1647⟩,⟨Z2651,Z7092,Z2651,Z2651⟩,⟨Z3491,(R Z7812 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1150 21),(R (R Z4873 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2170,Z6329,Z2170,Z2170⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z7247 u10 10) u74 74),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u68 Z596 68),(R (R Z4032 u8 8) u72 72),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1387 91),Z5261,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2369,Z6899,Z2369,Z2369⟩,⟨(R u121 Z3136 121),Z7402,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z754,(R Z4476 u36 36),Z754,Z754⟩,⟨Z1540,Z5656,Z1540,Z1540⟩,⟨(R u57 Z2490 57),(R Z7015 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3297,Z7566,Z3297,Z3297⟩⟩,⟨⟨Z922,(R (R Z4772 u8 8) u72 72),Z922,Z922⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6091,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u120 Z2690 120),Z7143,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3835,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R Z1198 u85 85),Z4980,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2233 44),(R Z6462 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z651,Z4140,Z651,Z651⟩,⟨(R u27 Z1404 27),(R Z5432 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,Z6918,Z2401,Z2401⟩,⟨Z3181,Z7439,Z3181,Z3181⟩⟩,⟨⟨Z778,Z4552,Z778,Z778⟩,⟨(R u27 Z1564 27),Z5737,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u34 Z2560 34),(R (R Z7039 u10 10) u74 74),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3321,Z7680,Z3321,Z3321⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4796 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),(R (R Z6169 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),Z7169,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1031 68),(R (R Z4823 u8 8) u72 72),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1999 101),(R (R Z6218 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2797,(R (R Z7199 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3890,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5116,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2310 101),(R Z6612 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),Z7319,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z699,Z4272,Z699,Z699⟩,⟨Z1483,(R Z5488 u22 22),Z1483,Z1483⟩,⟨(R u44 Z2436 44),(R Z6951 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3234,Z7484,Z3234,Z3234⟩⟩,⟨⟨Z813,Z4688,Z813,Z813⟩,⟨Z1620,Z5822,Z1620,Z1620⟩,⟨Z2623,Z7076,Z2623,Z2623⟩,⟨Z3443,Z7787,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3750,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1138,(R (R Z4856 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u121 Z2102 121),Z6272,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2841 120),(R (R Z7233 u10 10) u74 74),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z534,(R (R Z4004 u8 8) u72 72),Z534,Z534⟩,⟨(R Z1356 u74 74),Z5178,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2348,Z6706,Z2348,Z2348⟩,⟨(R u44 Z3069 44),(R Z7373 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨Z1519,(R Z5544 u36 36),Z1519,Z1519⟩,⟨(R u44 Z2453 44),(R Z7001 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3274,(R Z7541 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4756 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1653,Z6066,Z1653,Z1653⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7110 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3512,(R Z7817 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1160 21),(R (R Z4880 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2209,Z6358,Z2209,Z2209⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7261 u10 10) u74 74),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z621,(R (R Z4044 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1391 91),Z5292,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,(R (R Z6903 u10 10) u74 74),Z2377,Z2377⟩,⟨(R u121 Z3143 121),Z7407,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z759,(R Z4516 u36 36),Z759,Z759⟩,⟨Z1544,Z5690,Z1544,Z1544⟩,⟨(R u121 Z2529 121),Z7025,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3302,Z7656,Z3302,Z3302⟩⟩,⟨⟨Z930,(R (R Z4777 u8 8) u72 72),Z930,Z930⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6095,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨Z2697,(R Z7149 u104 104),Z2697,Z2697⟩,Z3568⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3858,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5022,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 Z2242 44),Z6498,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2944 121),(R (R Z7284 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z668,Z4154,Z668,Z668⟩,⟨(R u91 Z1423 91),(R (R Z5444 u22 22) u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2407 u39 39),Z6927,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3198,Z7458,Z3198,Z3198⟩⟩,⟨⟨Z784,(R Z4568 u36 36),Z784,Z784⟩,⟨(R u27 Z1571 27),(R Z5758 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2574,Z2574⟩,⟨Z3341,Z7703,Z3341,Z3341⟩⟩,⟨⟨(R u91 Z982 91),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),(R (R Z6176 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7176 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,(R (R Z4827 u8 8) u72 72),Z1037,Z1037⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z6222 u10 10) u74 74),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2817,(R (R Z7204 u10 10) u74 74),Z2817,Z2817⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3978 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5128 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6620 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),Z7338,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z706,Z4308,Z706,Z706⟩,⟨(R Z1498 u85 85),(R Z5500 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2440 44),Z6956,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3257,(R Z7504 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z822,Z4724,Z822,Z822⟩,⟨Z1628,Z6030,Z1628,Z1628⟩,⟨Z2632,Z7080,Z2632,Z2632⟩,⟨Z3449,(R Z7804 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3755,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1142 u85 85),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2117,Z6293,Z2117,Z2117⟩,⟨(R u120 Z2889 120),(R (R Z7237 u10 10) u74 74),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z5199,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6887,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3101 u108 108),Z7384,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z732,Z4416,Z732,Z732⟩,⟨Z1531,Z5599,Z1531,Z1531⟩,⟨Z2465,Z7006,Z2465,Z2465⟩,⟨Z3283,(R Z7545 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4760 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1657,Z6078,Z1657,Z1657⟩,⟨(R u120 Z2679 120),Z7115,(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3521,Z7836,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3817,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1182,(R (R Z4886 u8 8) u72 72),Z1182,Z1182⟩,⟨(R Z2220 u108 108),(R Z6372 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4064 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),(R Z5376 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2381,Z2381⟩,⟨Z3155,(R Z7426 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z768,Z4528,Z768,Z768⟩,⟨Z1548,(R Z5710 u36 36),Z1548,Z1548⟩,⟨(R u34 Z2544 34),Z7030,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3306,(R Z7663 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z934,(R (R Z4783 u8 8) u72 72),Z934,Z934⟩,⟨Z1815,Z6110,Z1815,Z1815⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7159,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3575⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3862,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1229,Z5033,Z1229,Z1229⟩,⟨Z2276,(R Z6572 u104 104),Z2276,Z2276⟩,⟨(R u57 Z2948 57),(R (R Z7290 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z673,Z4182,Z673,Z673⟩,⟨(R u91 Z1427 91),(R Z5461 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2416,Z6932,Z2416,Z2416⟩,⟨Z3202,(R Z7463 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z796,(R Z4582 u36 36),Z796,Z796⟩,⟨(R u91 Z1585 91),(R Z5772 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u98 98),(R (R Z7050 u10 10) u74 74),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3376,Z7730,Z3376,Z3376⟩⟩,⟨⟨Z1000,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1000,Z1000⟩,⟨(R u101 Z1899 101),(R (R Z6188 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7183 u10 10) u74 74),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29235 ok29235)
