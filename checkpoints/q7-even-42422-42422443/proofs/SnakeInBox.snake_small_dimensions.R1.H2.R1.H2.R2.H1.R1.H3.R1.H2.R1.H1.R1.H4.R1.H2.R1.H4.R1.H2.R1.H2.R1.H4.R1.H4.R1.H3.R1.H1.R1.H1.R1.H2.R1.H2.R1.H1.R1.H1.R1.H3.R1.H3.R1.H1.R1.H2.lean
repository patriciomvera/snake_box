import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22425 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 109964250529850) (lf 90119) (lf 90119)) (node (lf 8855234388183685070992) (lf 1112496871911751728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 140202833862815) (lf 130852890460196) (lf 140202833862815) (lf 140202833862815)) (lf 3358995)) (node (node (lf 6420178585566483398790) (lf 1135032463510175844) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105565599989932) (lf 738665111048454152) (lf 105565599989932) (lf 105565599989932)) (node (lf 16175128745) (lf 15972958318) (lf 16175128745) (lf 16175128745)) (lf 3391829)) (node (node (lf 12819095707) (lf 1080987067414741036) (lf 12819095707) (lf 12819095707)) (node (lf 1679499) (lf 990882084149297164) (lf 1679499) (lf 1679499)) (lf 8855513644349823500462) (lf 107212988088350)) (node (node (lf 11879653543) (lf 129750358917132) (lf 11879653543) (lf 11879653543)) (node (lf 122609976631447) (lf 129751902421006) (lf 122609976631447) (lf 122609976631447)) (lf 9372081034554964132026) (lf 1134993976845107230))) (node (node (node (lf 1597579) (lf 1035935129564659776) (lf 1597579) (lf 1597579)) (node (lf 1387172460663054386) (lf 1112519962998456388) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1585337444088922192) (lf 90168543985700) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3195173)) (node (node (lf 10403111059) (lf 1144050657881211000) (lf 10403111059) (lf 10403111059)) (node (lf 17114341567) (lf 8117360100739585015816) (lf 17114341567) (lf 17114341567)) (node (lf 1117019166727536808) (lf 8707854091473201627184) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3375461)) (node (node (lf 15033680016) (lf 1144046261780856928) (lf 15033680016) (lf 15033680016)) (node (lf 5436465223) (lf 96762392346636) (lf 5436465223) (lf 5436465223)) (lf 2056371) (lf 116561319952468)) (node (node (lf 59926403915789) (lf 84667764465690) (lf 59926403915789) (lf 59926403915789)) (node (lf 136354475983048) (lf 999877188910628878) (lf 136354475983048) (lf 136354475983048)) (lf 70927023595583) (lf 1035935127954047016))) (node (node (node (lf 2617368583) (lf 16107765771) (lf 2617368583) (lf 2617368583)) (node (lf 1466519) (lf 129754385449040) (lf 1466519) (lf 1466519)) (node (lf 64328745918533) (lf 11811733552) (lf 64328745918533) (lf 64328745918533)) (lf 3391797)) (node (node (lf 14429642899) (lf 139651399680126) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 990866693402886152) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 8707854102468317904964) (lf 68726792429613) (lf 68726792429613)) (lf 3342701)) (node (node (lf 10773132750418941878306) (lf 74772159815688) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 22549241934) (lf 120952453726220) (lf 22549241934) (lf 22549241934)) (lf 16443416757) (lf 139651064135806)) (node (node (lf 105015240155279) (lf 999897534573559844) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569883) (lf 738675006653104154) (lf 14698569883) (lf 14698569883)) (lf 70926889590881) (lf 131954482970668))) (node (node (node (lf 900812294115631238) (lf 1135024763170685014) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16711622825) (lf 74775380721672) (lf 16711622825) (lf 16711622825)) (node (lf 15369543845) (lf 15838576710) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 837756402512576650) (lf 131954280759324) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12027664488512300269574) (lf 78073915621388) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9298226494919463764140) (lf 129750962896966) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506553)) (node (node (lf 15503581351) (lf 96760446189580) (lf 15503581351) (lf 15503581351)) (node (lf 14832804051) (lf 693632412638461966) (lf 14832804051) (lf 14832804051)) (lf 2056315) (lf 107215269134364)) (node (node (lf 1369129474381430828) (lf 1466438) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008927827197329612) (lf 84667764621338) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3547567) (lf 1026927929101942830)))) (node (node (node (node (lf 9518817198302440800262) (lf 1116999922454822970) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1466419) (lf 96762392371248) (lf 1466419) (lf 1466419)) (node (lf 9371954918371161194702) (lf 792723699739787300) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408153)) (node (node (lf 7600842271574514024582) (lf 1135033559263707238) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564735) (lf 738665114269679624) (lf 1564735) (lf 1564735)) (node (lf 16712081637) (lf 8191237171017337569328) (lf 16712081637) (lf 16712081637)) (lf 3424599)) (node (node (lf 12819095695) (lf 1080987068756918336) (lf 12819095695) (lf 12819095695)) (node (lf 1695883) (lf 90168543707148) (lf 1695883) (lf 1695883)) (lf 16175194349) (lf 94567664803884)) (node (node (lf 11879653541) (lf 8590352396) (lf 11879653541) (lf 11879653541)) (node (lf 16711868629) (lf 792711604440793102) (lf 16711868629) (lf 16711868629)) (lf 14020088513050675347548) (lf 878297596123529256))) (node (node (node (lf 7158066364012550996100) (lf 1116999922857476160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515701) (lf 120958292295750) (lf 1515701) (lf 1515701)) (node (lf 1843421) (lf 1071946878650286116) (lf 1843421) (lf 1843421)) (lf 3408169)) (node (node (lf 14228275332) (lf 16107307036) (lf 14228275332) (lf 14228275332)) (node (lf 17114325167) (lf 882780299124572168) (lf 17114325167) (lf 17114325167)) (node (lf 7315742819) (lf 8781713125362212110384) (lf 7315742819) (lf 7315742819)) (lf 3359079)) (node (node (lf 15033958544) (lf 135800021213210) (lf 15033958544) (lf 15033958544)) (node (lf 6375989319) (lf 107756837699596) (lf 6375989319) (lf 6375989319)) (lf 8121131093) (lf 125353990381668)) (node (node (lf 15906218149) (lf 792723697793630244) (lf 15906218149) (lf 15906218149)) (node (lf 6241869907) (lf 990869989521752078) (lf 6241869907) (lf 6241869907)) (lf 140204578824415) (lf 1116999921246863400))) (node (node (node (lf 11208302727) (lf 136352865214584) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361316282518) (lf 122057804218462) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 13134604257418382426180) (lf 129754184122416) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424567)) (node (node (lf 963857191810515078) (lf 139654084034686) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1859779) (lf 8781713103371979554824) (lf 1859779) (lf 1859779)) (node (lf 13429788191944845590572) (lf 122052099571782) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 1112510063367127048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107603027) (lf 999920069864292364) (lf 6107603027) (lf 6107603027)) (lf 974935) (lf 107215269134360)) (node (node (lf 131404458745999) (lf 1112518861339328548) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725987057755) (lf 129752707727386) (lf 68725987057755) (lf 68725987057755)) (lf 14167680482238421467232) (lf 1135014320024813612))) (node (node (node (lf 221195) (lf 1035951072684589152) (lf 221195) (lf 221195)) (node (lf 12819325083) (lf 639585918575034376) (lf 12819325083) (lf 12819325083)) (node (lf 134705543946405) (lf 14898937936) (lf 134705543946405) (lf 134705543946405)) (lf 3342661)) (node (node (lf 51129237069837) (lf 131956428505116) (lf 51129237069837) (lf 51129237069837)) (node (lf 1646789) (lf 882790193923571724) (lf 1646789) (lf 1646789)) (node (lf 69826438291503) (lf 1071977664975962192) (lf 69826438291503) (lf 69826438291503)) (lf 3219847)) (node (node (lf 22542605918217) (lf 135802839924748) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443416773) (lf 7231862345302922264590) (lf 16443416773) (lf 16443416773)) (lf 8523833435) (lf 16106356747)) (node (node (lf 132503030849709) (lf 2023504) (lf 132503030849709) (lf 132503030849709)) (node (lf 1135030266232471756) (lf 990876586591518746) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3227913) (lf 1116988374428614702)))) (node (node (node (node (lf 1335429) (lf 109964250579008) (lf 1335429) (lf 1335429)) (node (lf 417811) (lf 1112510066051481648) (lf 417811) (lf 417811)) (node (lf 9371954918370892693662) (lf 8781442902787499622436) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522841)) (node (node (lf 11879456905) (lf 136355549569144) (lf 11879456905) (lf 11879456905)) (node (lf 8523358271) (lf 9127460872) (lf 8523358271) (lf 8523358271)) (node (lf 16711983273) (lf 990888681219342384) (lf 16711983273) (lf 16711983273)) (lf 3195229)) (node (node (lf 122606218076303) (lf 1008922878186094676) (lf 122606218076303) (lf 122606218076303)) (node (lf 1794187) (lf 655372) (lf 1794187) (lf 1794187)) (lf 132507124990128) (lf 107214464483380)) (node (node (lf 12416589993) (lf 16577052686) (lf 12416589993) (lf 12416589993)) (node (lf 15101239497) (lf 8707655914397899292686) (lf 15101239497) (lf 15101239497)) (lf 139104664527069) (lf 878307491728326696))) (node (node (node (lf 1351813) (lf 1144021520621748288) (lf 1351813) (lf 1351813)) (node (lf 466967) (lf 122057803939910) (lf 466967) (lf 466967)) (node (lf 7181492323) (lf 8781641061171104284708) (lf 7181492323) (lf 7181492323)) (lf 3408175)) (node (node (lf 14228553860) (lf 131952939237420) (lf 14228553860) (lf 14228553860)) (node (lf 70922862534705) (lf 74775381196808) (lf 70922862534705) (lf 70922862534705)) (node (lf 13355992209000642732130) (lf 1062957271447289924) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3506535)) (node (node (lf 1017911383462019235) (lf 738665113665699848) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 6375989263) (lf 1062957271447273484) (lf 6375989263) (lf 6375989263)) (lf 8389566517) (lf 16107307019)) (node (node (lf 34637904994319) (lf 98417297113124) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376087579) (lf 8707854072781503954958) (lf 6376087579) (lf 6376087579)) (lf 1148555360443547838) (lf 878297596391964716))) (node (node (node (lf 145137145552902) (lf 139651400097918) (lf 145137145552902) (lf 145137145552902)) (node (lf 4362543145) (lf 792708304429219848) (lf 4362543145) (lf 4362543145)) (node (lf 15369789605) (lf 120959433146436) (lf 15369789605) (lf 15369789605)) (lf 3359035)) (node (node (lf 1261038683667218440) (lf 109963242799128) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 178127595151426) (lf 9529573388) (lf 178127595151426) (lf 178127595151426)) (node (lf 132507057823917) (lf 999920069864292422) (lf 132507057823917) (lf 132507057823917)) (lf 3506547)) (node (node (lf 8412526040113556504708) (lf 135799215603724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043744303020015894674) (lf 1062971565098647564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639) (lf 123158389325848)) (node (node (lf 1071961176731410574) (lf 135800692932644) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 53332555767837) (lf 792718202181648410) (lf 53332555767837) (lf 53332555767837)) (lf 3195139) (lf 864786795295408174))) (node (node (node (lf 147337511018506) (lf 1117015865977405536) (lf 147337511018506) (lf 147337511018506)) (node (lf 12953542829) (lf 639585922467348488) (lf 12953542829) (lf 12953542829)) (node (lf 13208400242012121219110) (lf 122060555403356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293511)) (node (node (lf 1302559) (lf 1080958479172468766) (lf 1302559) (lf 1302559)) (node (lf 745551) (lf 1062934181702746124) (lf 745551) (lf 745551)) (node (lf 13503584176538181550126) (lf 122054381387856) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707)) (node (node (lf 31338833158153) (lf 16576462860) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761367) (lf 8707601871202370748430) (lf 1761367) (lf 1761367)) (lf 17114833147) (lf 878294296917508126)) (node (node (lf 132504104607919) (lf 14898937907) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701911) (lf 84670985928730) (lf 69825498701911) (lf 69825498701911)) (lf 3244301) (lf 1144021519413788718)))) (node (node (node (node (lf 1335431) (lf 1008913531800387648) (lf 1335431) (lf 1335431)) (node (lf 1466515) (lf 135802839941188) (lf 1466515) (lf 1466515)) (node (lf 70925010329693) (lf 90165322760228) (lf 70925010329693) (lf 70925010329693)) (lf 3408159)) (node (node (lf 10109185075051814371347) (lf 139654083993726) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4228243487) (lf 9127854088) (lf 4228243487) (lf 4228243487)) (node (lf 16174882985) (lf 990888681219424304) (lf 16174882985) (lf 16174882985)) (lf 3318163)) (node (node (lf 15100797073) (lf 139654084493438) (lf 15100797073) (lf 15100797073)) (node (lf 15906480325) (lf 15972810764) (lf 15906480325) (lf 15906480325)) (lf 679987) (lf 107215269789760)) (node (node (lf 1417261) (lf 738675004706947098) (lf 1417261) (lf 1417261)) (node (lf 1117015867253227720) (lf 8707745986390446866446) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1139548161054703836) (lf 963877533915988008))) (node (node (node (lf 1006706695) (lf 125357748478052) (lf 1006706695) (lf 1006706695)) (node (lf 1515699) (lf 16576938054) (lf 1515699) (lf 1515699)) (node (lf 1876069) (lf 999889285820432420) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 5838675991) (lf 131954281414720) (lf 5838675991) (lf 5838675991)) (node (lf 1581241) (lf 74775381278728) (lf 1581241) (lf 1581241)) (node (lf 16040943843) (lf 1062957271447371844) (lf 16040943843) (lf 16040943843)) (lf 3178861)) (node (node (lf 55528357404707) (lf 882803942382665736) (lf 55528357404707) (lf 55528357404707)) (node (lf 16040714383) (lf 122052099489804) (lf 16040714383) (lf 16040714383)) (lf 16712114357) (lf 136349106659448)) (node (node (lf 11142328850567662002214) (lf 135800692539428) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832853147) (lf 1071934785230585870) (lf 14832853147) (lf 14832853147)) (lf 70927023841345) (lf 109964250415148))) (node (node (node (lf 756683911430455428) (lf 1008923977362178134) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8120639529) (lf 990866690986311688) (lf 8120639529) (lf 8120639529)) (node (lf 16443613413) (lf 13154385988) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 32437673631771) (lf 131952669949980) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412634141899923931268) (lf 990869989521211404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298240007368016167116) (lf 1062971565098647622) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408249)) (node (node (lf 6912548903) (lf 417804) (lf 6912548903) (lf 6912548903)) (node (lf 1531287651155091538) (lf 129750962896908) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 1693419988264583224) (lf 138547794247704)) (node (node (lf 35737416622125) (lf 13154803780) (lf 35737416622125) (lf 35737416622125)) (node (lf 12839366271999406669852) (lf 882790194729222170) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3416479) (lf 954870335063883822))) (node (node (node (lf 9961593097067773902854) (lf 1144037463741677664) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953493677) (lf 693629114103578632) (lf 12953493677) (lf 12953493677)) (node (lf 1108016365720846502) (lf 129757271130206) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211601)) (node (node (lf 52231030431759) (lf 1144046258022760488) (lf 52231030431759) (lf 52231030431759)) (node (lf 1695949) (lf 792723697592205324) (lf 1695949) (lf 1695949)) (lf 140203907735727) (lf 13087408139)) (node (node (lf 10920724719606218145800) (lf 122052099334156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12618104419007622332438) (lf 9530032142) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816747) (lf 1008913529518686238)) (node (node (lf 132503030800529) (lf 15972810803) (lf 132503030800529) (lf 132503030800529)) (node (lf 69825364418591) (lf 11006509092) (lf 69825364418591) (lf 69825364418591)) (lf 3162383) (lf 131954483036212))))) (node (node (node (node (node (lf 155655) (lf 1008908580441292858) (lf 155655) (lf 155655)) (node (lf 8855301943827497320592) (lf 98418102419504) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202699612375) (lf 11006902308) (lf 140202699612375) (lf 140202699612375)) (lf 3391763)) (node (node (lf 7600770206283894702214) (lf 1144039662764933220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138551351525556) (lf 8117306057544056471560) (lf 138551351525556) (lf 138551351525556)) (node (lf 16711999689) (lf 882802288686039088) (lf 16711999689) (lf 16711999689)) (lf 3490133)) (node (node (lf 14966579355) (lf 1135039059036438572) (lf 14966579355) (lf 14966579355)) (node (lf 1695939) (lf 999889283538255884) (lf 1695939) (lf 1695939)) (lf 9372026984762365821102) (lf 92368640737291)) (node (node (lf 11342766217) (lf 135805524606988) (lf 11342766217) (lf 11342766217)) (node (lf 1108007568553951382) (lf 130851414065166) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701) (lf 1135014319085289502))) (node (node (node (lf 1335443) (lf 131954281373760) (lf 1335443) (lf 1335443)) (node (lf 11363716797751741530148) (lf 12013142086) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101321437) (lf 990882084149657636) (lf 15101321437) (lf 15101321437)) (lf 3227941)) (node (node (lf 14161207443) (lf 1144052853146370172) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 8707655911099364409352) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664285675688) (lf 8781641067768174051376) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3391845)) (node (node (lf 15033958558) (lf 1135043461646352504) (lf 15033958558) (lf 15033958558)) (node (lf 6376005711) (lf 990888681219162124) (lf 6376005711) (lf 6376005711)) (lf 9224480056518695862450) (lf 117660831580246)) (node (node (lf 11879686309) (lf 999883785980239898) (lf 11879686309) (lf 11879686309)) (node (lf 136354475966664) (lf 1062927584633339918) (lf 136354475966664) (lf 136354475966664)) (lf 69827243663455) (lf 131952670761000))) (node (node (node (lf 4764852231) (lf 16107765899) (lf 4764852231) (lf 4764852231)) (node (lf 1564839) (lf 135805524607056) (lf 1564839) (lf 1564839)) (node (lf 64328745918501) (lf 11811815472) (lf 64328745918501) (lf 64328745918501)) (lf 3522869)) (node (node (lf 10671546503) (lf 131956428898400) (lf 10671546503) (lf 10671546503)) (node (lf 581699) (lf 8707863076682223829000) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 8707863109667572662340) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162479)) (node (node (lf 10773348923201055662114) (lf 98415418146824) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 184724396580942) (lf 129749620490252) (lf 184724396580942) (lf 184724396580942)) (lf 991351) (lf 107213658325016)) (node (node (lf 131404458762415) (lf 1112511164757819428) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846119067) (lf 8707601877799440515098) (lf 16846119067) (lf 16846119067)) (lf 70926889590849) (lf 1116987274916986924))) (node (node (node (lf 900812294115631236) (lf 1135024766928781398) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1116998273120764072) (lf 6051171642093026263048) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 134706081079493) (lf 15972810822) (lf 134706081079493) (lf 134706081079493)) (lf 3227973)) (node (node (lf 981871590588432522) (lf 116561655005212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736546106338197510) (lf 738675003700232204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9298240007367613317292) (lf 130850474541126) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539321)) (node (node (lf 8486285992611741450374) (lf 96765009592332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832804037) (lf 693632413309550606) (lf 14832804037) (lf 14832804037)) (lf 8389615707) (lf 13423370268)) (node (node (lf 1369129474381414440) (lf 655411) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1135030266232520916) (lf 999883785980395546) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3383707) (lf 1035935128356700206)))) (node (node (node (node (lf 1106053) (lf 1135009370007896122) (lf 1106053) (lf 1106053)) (node (lf 434227) (lf 96765009854512) (lf 434227) (lf 434227)) (node (lf 8265145767599913156766) (lf 8117360116132747804708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424537)) (node (node (lf 9731956873) (lf 1135033563021803622) (lf 9731956873) (lf 9731956873)) (node (lf 4362592315) (lf 96766150443016) (lf 4362592315) (lf 4362592315)) (node (lf 16175112393) (lf 8707746005082144538672) (lf 16175112393) (lf 16175112393)) (lf 3473751)) (node (node (lf 14966579343) (lf 1117024661869101120) (lf 14966579343) (lf 14966579343)) (node (lf 1794243) (lf 11811553292) (lf 1794243) (lf 1794243)) (lf 132507192107185) (lf 107213927612460)) (node (node (lf 101716168319113) (lf 8590909452) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101255881) (lf 792711605111881742) (lf 15101255881) (lf 15101255881)) (lf 139105067180253) (lf 878300894658461736))) (node (node (node (lf 1122437) (lf 1135012668542779456) (lf 1122437) (lf 1122437)) (node (lf 1482917) (lf 120954265763910) (lf 1482917) (lf 1482917)) (node (lf 1859683) (lf 90168544067620) (lf 1859683) (lf 1859683)) (lf 3424553)) (node (node (lf 14228553874) (lf 109961767157790) (lf 14228553874) (lf 14228553874)) (node (lf 17114325151) (lf 8707745983091911983112) (lf 17114325151) (lf 17114325151)) (node (lf 8255283307) (lf 107757508804676) (lf 8255283307) (lf 8255283307)) (lf 3408231)) (node (node (lf 10699552943005363372067) (lf 2023475) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 7449731143) (lf 107757508788236) (lf 7449731143) (lf 7449731143)) (lf 8121131061) (lf 125357412974692)) (node (node (lf 129754184655012) (lf 792723702357032996) (lf 129754184655012) (lf 129754184655012)) (node (lf 8255152219) (lf 999877188910710798) (lf 8255152219) (lf 8255152219)) (lf 140203773386943) (lf 1134999474403246120))) (node (node (node (lf 10134610055) (lf 138551888011388) (lf 10134610055) (lf 10134610055)) (node (lf 4362543157) (lf 639585914816921608) (lf 4362543157) (lf 4362543157)) (node (lf 13134604257418382426148) (lf 11812208688) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473719)) (node (node (lf 153933305790472) (lf 16106356760) (lf 153933305790472) (lf 153933305790472)) (node (lf 1613893) (lf 1062924287440945160) (lf 1613893) (lf 1613893)) (node (lf 1639378441399468076) (lf 129749620490310) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3359091)) (node (node (lf 8412526040113757855906) (lf 999873890375589896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5704933395) (lf 1062970465587003404) (lf 5704933395) (lf 5704933395)) (lf 2040055) (lf 13422911512)) (node (node (lf 855780697969049742) (lf 1071946879254511652) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 68725718605909) (lf 130852219371546) (lf 68725718605909) (lf 68725718605909)) (lf 14167680482238421270592) (lf 1144008872681259052))) (node (node (node (lf 1171595) (lf 131956428857440) (lf 1171595) (lf 1171595)) (node (lf 16845856923) (lf 639585919246123016) (lf 16845856923) (lf 16845856923)) (node (lf 1892455) (lf 15838576720) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 156132597514252) (lf 138554572242972) (lf 156132597514252) (lf 156132597514252)) (node (lf 13490495625) (lf 84667093172236) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538450182222) (lf 120954869743696) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3416479)) (node (node (lf 26940786663433) (lf 4698038284) (lf 26940786663433) (lf 26940786663433)) (node (lf 1745093) (lf 738668408912248846) (lf 1745093) (lf 1745093)) (lf 8523833403) (lf 136352529055772)) (node (node (lf 97318524493969) (lf 14764703795) (lf 97318524493969) (lf 97318524493969)) (node (lf 1826911) (lf 999883785980477466) (lf 1826911) (lf 1826911)) (lf 3326217) (lf 1116999921649516590)))) (node (node (node (node (lf 1597573) (lf 963875882702389312) (lf 1597573) (lf 1597573)) (node (lf 1482931) (lf 999895880608145456) (lf 1482931) (lf 1482931)) (node (lf 9371950412022486253726) (lf 882795691616272420) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162395)) (node (node (lf 96766755192968) (lf 138554572365948) (lf 96766755192968) (lf 96766755192968)) (node (lf 4228341807) (lf 120955406614536) (lf 4228341807) (lf 4228341807)) (node (lf 15369576617) (lf 999895880608301104) (lf 15369576617) (lf 15369576617)) (lf 3277149)) (node (node (lf 122606218043535) (lf 1135023667752697940) (lf 122606218043535) (lf 122606218043535)) (node (lf 1925259) (lf 14764703756) (lf 1925259) (lf 1925259)) (lf 958515) (lf 102264246198330)) (node (node (lf 11879653513) (lf 98415820718094) (lf 11879653513) (lf 11879653513)) (node (lf 16711950549) (lf 8781442890692871716878) (lf 16711950549) (lf 16711950549)) (lf 16980549869) (lf 109962438205480))) (node (node (node (lf 1613957) (lf 116561655914580) (lf 1613957) (lf 1613957)) (node (lf 417815) (lf 8590508083) (lf 417815) (lf 417815)) (node (lf 15369789603) (lf 990882086565675044) (lf 15369789603) (lf 15369789603)) (lf 3440943)) (node (node (lf 1237015) (lf 1144009972528431150) (lf 1237015) (lf 1237015)) (node (lf 1441187619047669808) (lf 990866690986868744) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040960235) (lf 1071964470836248644) (lf 16040960235) (lf 16040960235)) (lf 3539303)) (node (node (lf 1351717) (lf 9127223304) (lf 1351717) (lf 1351717)) (node (lf 7449731087) (lf 1071964470836232204) (lf 7449731087) (lf 7449731087)) (lf 7852564565) (lf 16107307147)) (node (node (lf 61026184060943) (lf 90165322604580) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967087323) (lf 8781641049076476379150) (lf 14967087323) (lf 14967087323)) (lf 1148553160883421374) (lf 864785695783780396))) (node (node (node (lf 145138219294726) (lf 131955623551060) (lf 145138219294726) (lf 145138219294726)) (node (lf 4362543129) (lf 882780298318807048) (lf 4362543129) (lf 4362543129)) (node (lf 130307497681093) (lf 122058944790596) (lf 130307497681093) (lf 130307497681093)) (lf 3391803)) (node (node (lf 153935386189832) (lf 109963645501464) (lf 153935386189832) (lf 153935386189832)) (node (lf 125908377247941) (lf 792711602964119564) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091565) (lf 1062970465587003462) (lf 139104396091565) (lf 139104396091565)) (lf 3539315)) (node (node (lf 8412526040113757855876) (lf 90163376324620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1744981) (lf 1071978764487606284) (lf 1744981) (lf 1744981)) (lf 2039929) (lf 16107266072)) (node (node (lf 1071961176664227982) (lf 11811577904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057693) (lf 8707655920994969059354) (lf 68725987057693) (lf 68725987057693)) (lf 3227907) (lf 878307492130979886))) (node (node (node (lf 1206988891270258698) (lf 1135030260728823904) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16980123835) (lf 6051225685288554807304) (lf 16980123835) (lf 16980123835)) (node (lf 13208400238163494748198) (lf 129757136912476) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162443)) (node (node (lf 17044242358287) (lf 1144046257351671838) (lf 17044242358287) (lf 17044242358287)) (node (lf 876623) (lf 1071941381091704844) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 130850474541136) (lf 140203907735783) (lf 140203907735783)) (lf 3441023)) (node (node (lf 31339370061833) (lf 12013142028) (lf 31339370061833) (lf 31339370061833)) (node (lf 52232641470535) (lf 738668412804562958) (lf 52232641470535) (lf 52232641470535)) (lf 16980599019) (lf 878307491057238046)) (node (node (lf 132503030849681) (lf 14899634270) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332690001951) (lf 96768029491236) (lf 53332690001951) (lf 53332690001951)) (lf 3260685) (lf 864790093830291508)))) (node (node (node (node (lf 1597575) (lf 1026926277485690944) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 107757508788275) (lf 1482805) (lf 1482805)) (node (lf 70925010329681) (lf 990882084149575716) (lf 70925010329681) (lf 70925010329681)) (lf 3440927)) (node (node (lf 1237139) (lf 139654084452478) (lf 1237139) (lf 1237139)) (node (lf 8523341855) (lf 7231916385199915925512) (lf 8523341855) (lf 8523341855)) (node (lf 1117024664420122824) (lf 1062946276331094064) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3490145)) (node (node (lf 15101075615) (lf 9150621006130030886998) (lf 15101075615) (lf 15101075615)) (node (lf 15906611405) (lf 1048588) (lf 15906611405) (lf 15906611405)) (lf 111830139851395718072385586) (lf 13422952459)) (node (node (lf 26941055082509) (lf 10335182874) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159665344712) (lf 882783600880680974) (lf 123159665344712) (lf 123159665344712)) (lf 2089087) (lf 1008898684836642856))) (node (node (node (lf 1543577607) (lf 125357748936804) (lf 1543577607) (lf 1543577607)) (node (lf 1564857) (lf 120952453726259) (lf 1564857) (lf 1564857)) (node (lf 59930162520133) (lf 8781713118765142343716) (lf 59930162520133) (lf 59930162520133)) (lf 3309873)) (node (node (lf 2080563219) (lf 16107765904) (lf 2080563219) (lf 2080563219)) (node (lf 1581233) (lf 8191345235418162102280) (lf 1581233) (lf 1581233)) (node (lf 16846282987) (lf 1071964470836330564) (lf 16846282987) (lf 16846282987)) (lf 3195245)) (node (node (lf 29140078370853) (lf 1112496869227397128) (lf 29140078370853) (lf 29140078370853)) (node (lf 130856783569038) (lf 129749620408332) (lf 130856783569038) (lf 130856783569038)) (lf 16980549861) (lf 136352529252472)) (node (node (lf 91277957943850287122137102) (lf 990882084149420068) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967070931) (lf 90170288537626) (lf 14967070931) (lf 14967070931)) (lf 70927023808609) (lf 1008900883859898412))) (node (node (node (lf 900799099506311300) (lf 131955757768790) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8120639513) (lf 999873890375270408) (lf 8120639513) (lf 8120639513)) (node (lf 15906676933) (lf 655430) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 50029859659795) (lf 131952938418204) (lf 50029859659795) (lf 50029859659795)) (node (lf 8412670170696942895236) (lf 999877188910170124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368016167084) (lf 1071978764487606342) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424633)) (node (node (lf 6912598055) (lf 1466380) (lf 6912598055) (lf 6912598055)) (node (lf 14832804051) (lf 130850474541068) (lf 14832804051) (lf 14832804051)) (lf 1693423836756623416) (lf 138551552344088)) (node (node (lf 35737416622121) (lf 13154312260) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441861148) (lf 8191237158922709663770) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3449251) (lf 963877534318641198))) (node (node (node (lf 9961593105863866925062) (lf 131956697292900) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16980123829) (lf 693629114774667272) (lf 16980123829) (lf 16980123829)) (node (lf 16711999717) (lf 130856782774366) (lf 16711999717) (lf 16711999717)) (lf 3244369)) (node (node (lf 10551960982613777399830) (lf 1080966176693501996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1679555) (lf 882795691481792524) (lf 1679555) (lf 1679555)) (lf 140203773452463) (lf 9664815128)) (node (node (lf 97318121824421) (lf 122053777408012) (lf 97318121824421) (lf 97318121824421)) (node (lf 14967038163) (lf 9530114062) (lf 14967038163) (lf 14967038163)) (lf 17114816731) (lf 131951999672350)) (node (node (lf 132504104607889) (lf 1466496) (lf 132504104607889) (lf 132504104607889)) (node (lf 105785658228184424664186958) (lf 120957285662756) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211535) (lf 1116999922052169780))))) (node (node (node (node (node (lf 286727) (lf 1008913531397734458) (lf 286727) (lf 286727)) (node (lf 8855301943827497287824) (lf 96765009772592) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 140202699579599) (lf 7231916400593078714404) (lf 140202699579599) (lf 140202699579599)) (lf 3522835)) (node (node (lf 7600842263877932630150) (lf 131956831510630) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138551351525548) (lf 8707601867903835865096) (lf 138551351525548) (lf 138551351525548)) (node (lf 16711999657) (lf 882802289357127728) (lf 16711999657) (lf 16711999657)) (lf 3359063)) (node (node (lf 10671546511) (lf 1144046258291195948) (lf 10671546511) (lf 10671546511)) (node (lf 1794255) (lf 1062939679260966924) (lf 1794255) (lf 1794255)) (lf 9372026984762097385646) (lf 92368641548328)) (node (node (lf 101716705222821) (lf 130849266098188) (lf 101716705222821) (lf 101716705222821)) (node (lf 15101255893) (lf 9530507278) (lf 15101255893) (lf 15101255893)) (lf 70926889607261) (lf 774711504212951080))) (node (node (node (lf 1597587) (lf 131954483134528) (lf 1597587) (lf 1597587)) (node (lf 1387172460461703204) (lf 7986610246) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101321437) (lf 999889283538616356) (lf 15101321437) (lf 15101321437)) (lf 3309861)) (node (node (lf 14161240211) (lf 1144052856904466556) (lf 14161240211) (lf 14161240211)) (node (lf 17114325179) (lf 8781442887394336833544) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 8707863098672456384560) (lf 1925227) (lf 1925227)) (lf 3457381)) (node (node (lf 123158188507280) (lf 1144050660901109880) (lf 123158188507280) (lf 123158188507280)) (node (lf 7449747535) (lf 999895880608120844) (lf 7449747535) (lf 7449747535)) (lf 8389599349) (lf 123154967126112)) (node (node (lf 130304007577765) (lf 11006271524) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794139) (lf 1071934784022298638) (lf 1794139) (lf 1794139)) (lf 115457138711704186634616894) (lf 131954482937896))) (node (node (node (lf 9597689991) (lf 16107765955) (lf 9597689991) (lf 9597689991)) (node (lf 2023615) (lf 12013535312) (lf 2023615) (lf 2023615)) (node (lf 59930162274341) (lf 120958090969136) (lf 59930162274341) (lf 59930162274341)) (lf 3359031)) (node (node (lf 14429708439) (lf 136355549151352) (lf 14429708439) (lf 14429708439)) (node (lf 1614019) (lf 8781650052977196253192) (lf 1614019) (lf 1614019)) (node (lf 1639370194860933164) (lf 8781650085962545086532) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3285391)) (node (node (lf 10773348927599370608674) (lf 74774777298952) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 22549364817) (lf 130849266335756) (lf 22549364817) (lf 22549364817)) (lf 1040503) (lf 107214061027352)) (node (node (lf 131403519221903) (lf 1062939679261089828) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810525) (lf 96767358402586) (lf 1810525) (lf 1810525)) (lf 70926889394241) (lf 1116999921515298860))) (node (node (node (lf 106507) (lf 1026943869671735392) (lf 106507) (lf 106507)) (node (lf 1414197357364863026) (lf 78074452492296) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 134706081079461) (lf 1048646) (lf 134706081079461) (lf 134706081079461)) (lf 3260741)) (node (node (lf 981886983952621706) (lf 123158724870172) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12027736550504384708614) (lf 10334978060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 999920069864292432) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 1384489) (lf 107756703342604) (lf 1384489) (lf 1384489)) (node (lf 16443482325) (lf 90169483231246) (lf 16443482325) (lf 16443482325)) (lf 8389615675) (lf 123154631229468)) (node (node (lf 106114751783085) (lf 1466448) (lf 106114751783085) (lf 106114751783085)) (node (lf 1135030266232520908) (lf 1062934181703106586) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3178761) (lf 131953073414190)))) (node (node (node (node (lf 1138821) (lf 1135014320964337722) (lf 1138821) (lf 1138821)) (node (lf 483379) (lf 990888681219186736) (lf 483379) (lf 483379)) (node (lf 9371954918371161194654) (lf 8191147092427720228900) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3473689)) (node (node (lf 97316511015049) (lf 1144040762276560998) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362592303) (lf 107761266884616) (lf 4362592303) (lf 4362592303)) (node (lf 16175112361) (lf 8781532981377116962864) (lf 16175112361) (lf 16175112361)) (lf 3490135)) (node (node (lf 14966841503) (lf 1135039060378615872) (lf 14966841503) (lf 14966841503)) (node (lf 1925315) (lf 13153894412) (lf 1925315) (lf 1925315)) (lf 16175194289) (lf 95667176431662)) (node (node (lf 12416524453) (lf 16576937996) (lf 12416524453) (lf 12416524453)) (node (lf 16711950551) (lf 8117360104038119899150) (lf 16711950551) (lf 16711950551)) (lf 16980599021) (lf 878304193193394216))) (node (node (node (lf 11074084997) (lf 1135014321366990912) (lf 11074084997) (lf 11074084997)) (node (lf 2007221) (lf 135804450734150) (lf 2007221) (lf 2007221)) (node (lf 6913040483) (lf 8191345250811324891172) (lf 6913040483) (lf 6913040483)) (lf 3457321)) (node (node (lf 116560313335940) (lf 131951999713310) (lf 116560313335940) (lf 116560313335940)) (node (lf 1581121) (lf 74772159971336) (lf 1581121) (lf 1581121)) (node (lf 7449960547) (lf 990899676335620164) (lf 7449960547) (lf 7449960547)) (lf 3424615)) (node (node (lf 11208532131) (lf 135804450734131) (lf 11208532131) (lf 11208532131)) (node (lf 5302181903) (lf 990899676335603724) (lf 5302181903) (lf 5302181903)) (lf 8389566565) (lf 126453502009446)) (node (node (lf 1433647) (lf 882803944261713956) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 78073916162062) (lf 6241869851) (lf 6241869851)) (lf 1148555360443678942) (lf 1135014319756378152))) (node (node (node (lf 11208351879) (lf 138551888470140) (lf 11208351879) (lf 11208351879)) (node (lf 3825639449) (lf 738665108095467528) (lf 3825639449) (lf 3825639449)) (node (lf 15906676963) (lf 13153910852) (lf 15906676963) (lf 15906676963)) (lf 3506487)) (node (node (lf 153935386189846) (lf 131952669949976) (lf 153935386189846) (lf 153935386189846)) (node (lf 1459221260487139394) (lf 693632409685573644) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104396091627) (lf 130849266335814) (lf 139104396091627) (lf 139104396091627)) (lf 3391859)) (node (node (lf 8412490009117514285188) (lf 78068748238860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107619411) (lf 1071977664975962124) (lf 6107619411) (lf 6107619411)) (lf 2089207) (lf 13423370264)) (node (node (lf 1071961176731410598) (lf 98417297588260) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51133398294557) (lf 7231916395095520575514) (lf 51133398294557) (lf 51133398294557)) (lf 14167680482238152835136) (lf 1144021519279570988))) (node (node (node (lf 1269899) (lf 131956429316192) (lf 1269899) (lf 1269899)) (node (lf 1126004372998078618) (lf 8117206978352254140424) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808365639) (lf 15972810832) (lf 61029808365639) (lf 61029808365639)) (lf 3211591)) (node (node (lf 156136825397274) (lf 139654083887132) (lf 156136825397274) (lf 156136825397274)) (node (lf 13490495625) (lf 990876586591076364) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 1062971565098647632) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473789)) (node (node (lf 31339370061861) (lf 12013060108) (lf 31339370061861) (lf 31339370061861)) (node (lf 2007253) (lf 738668409583337486) (lf 2007253) (lf 2007253)) (lf 8255266875) (lf 138547794247708)) (node (node (lf 132503030849705) (lf 14765416540) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332690034775) (lf 1062934181703188506) (lf 53332690034775) (lf 53332690034775)) (lf 3178765) (lf 1135002772938129454)))) (node (node (node (node (lf 1138823) (lf 963877535526600768) (lf 1138823) (lf 1138823)) (node (lf 1532083) (lf 1112511165563125808) (lf 1532083) (lf 1532083)) (node (lf 1843297) (lf 882795692287361060) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 1204243) (lf 138554572824700) (lf 1204243) (lf 1204243)) (node (lf 4228341791) (lf 122054918258696) (lf 4228341791) (lf 4228341791)) (node (lf 16712081609) (lf 1062946276331012144) (lf 16712081609) (lf 16712081609)) (lf 3342685)) (node (node (lf 8191210140077751713934) (lf 131956429357152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8634058124478226382986) (lf 14898937868) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1007699) (lf 107214867136570)) (node (node (lf 12416524425) (lf 135799216062478) (lf 12416524425) (lf 12416524425)) (node (lf 16711852233) (lf 882783596988366862) (lf 16711852233) (lf 16711852233)) (lf 16980549853) (lf 109964250382376))) (node (node (node (lf 13221798021) (lf 117661167542358) (lf 13221798021) (lf 13221798021)) (node (lf 516119) (lf 12013535302) (lf 516119) (lf 516119)) (node (lf 15504007331) (lf 8707863092075386617892) (lf 15504007331) (lf 15504007331)) (lf 3522863)) (node (node (lf 1677910035) (lf 109963243552820) (lf 1677910035) (lf 1677910035)) (node (lf 1581247) (lf 1062924286098538504) (lf 1581247) (lf 1581247)) (node (lf 15906726115) (lf 107760730030148) (lf 15906726115) (lf 15906726115)) (lf 3359083)) (node (node (lf 24741763391523) (lf 12013600776) (lf 24741763391523) (lf 24741763391523)) (node (lf 16040845519) (lf 107760730013708) (lf 16040845519) (lf 16040845519)) (lf 7852564533) (lf 16107724944)) (node (node (lf 61026049777679) (lf 98417297195044) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832853203) (lf 8781650056275731136526) (lf 14832853203) (lf 14832853203)) (lf 70927023841401) (lf 878307491996762156))) (node (node (node (lf 145138219417609) (lf 131955624009812) (lf 145138219417609) (lf 145138219417609)) (node (lf 8120705081) (lf 74771488407560) (lf 8120705081) (lf 8120705081)) (node (lf 130307497681061) (lf 129755526299716) (lf 130307497681061) (lf 130307497681061)) (lf 3440955)) (node (node (lf 1269787) (lf 138551887888408) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 882783596853706764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507057627309) (lf 1071977664975962182) (lf 132507057627309) (lf 132507057627309)) (lf 3252619)) (node (node (lf 1368103) (lf 98417296834572) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 122054381387788) (lf 51132995625029) (lf 51132995625029)) (lf 1693423836756623476) (lf 16107724824)) (node (node (lf 1450033) (lf 12013928496) (lf 1450033) (lf 1450033)) (node (lf 68725718556701) (lf 8781442897289941483546) (lf 68725718556701) (lf 68725718556701)) (lf 3252619) (lf 109962840858670))) (node (node (node (lf 1171471) (lf 1135030264486920288) (lf 1171471) (lf 1171471)) (node (lf 16980074677) (lf 84671522357256) (lf 16980074677) (lf 16980074677)) (node (lf 16040911075) (lf 130856648556636) (lf 16040911075) (lf 16040911075)) (lf 3195211)) (node (node (lf 52228882915343) (lf 8264952085320225423400) (lf 52228882915343) (lf 52228882915343)) (node (lf 876635) (lf 84670985486348) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 8781650099156684619868) (lf 132507192058031) (lf 132507192058031)) (lf 3473791)) (node (node (lf 10920724719606218145828) (lf 120952453488652) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 52232641372183) (lf 96766553096206) (lf 52232641372183) (lf 52232641372183)) (lf 16980599003) (lf 109961767116830)) (node (node (lf 132504104607917) (lf 16577708126) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909938719) (lf 107763145932836) (lf 52232909938719) (lf 52232909938719)) (lf 3293453) (lf 109964250480692)))) (node (node (node (node (lf 1204363) (lf 1026927930309902400) (lf 1204363) (lf 1204363)) (node (lf 64325255864357) (lf 107764152664132) (lf 64325255864357) (lf 64325255864357)) (node (lf 70925010313297) (lf 1062939679261245476) (lf 70925010313297) (lf 70925010313297)) (lf 3490079)) (node (node (lf 1269907) (lf 1135043458626453624) (lf 1269907) (lf 1269907)) (node (lf 12953575611) (lf 792708305905909768) (lf 12953575611) (lf 12953575611)) (node (lf 1117024664420122792) (lf 1071953475720052784) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3514795)) (node (node (lf 15101075601) (lf 1144046261109768278) (lf 15101075601) (lf 15101075601)) (node (lf 129757137707204) (lf 882802288551657484) (lf 129757137707204) (lf 129757137707204)) (lf 2056439) (lf 13422952587)) (node (node (lf 59926672416805) (lf 792718200235491354) (lf 59926672416805) (lf 59926672416805)) (node (lf 136354475983060) (lf 78070694854670) (lf 136354475983060) (lf 136354475983060)) (lf 70927023824959) (lf 1008913530189774888))) (node (node (node (lf 4764803079) (lf 126457260105830) (lf 4764803079) (lf 4764803079)) (node (lf 1564851) (lf 120954265763920) (lf 1564851) (lf 1564851)) (node (lf 59930162520101) (lf 1062939680603734052) (lf 59930162520101) (lf 59930162520101)) (lf 3326257)) (node (node (lf 5838725143) (lf 136352864796792) (lf 5838725143) (lf 5838725143)) (node (lf 12953526449) (lf 8707854069482969071624) (lf 12953526449) (lf 12953526449)) (node (lf 1941613) (lf 107760730112068) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 55528357437477) (lf 74771488727048) (lf 55528357437477) (lf 55528357437477)) (node (lf 184724396580942) (lf 130849266253836) (lf 184724396580942) (lf 184724396580942)) (lf 16980549845) (lf 138548129915004)) (node (node (lf 97318524477583) (lf 990882085961695268) (lf 97318524477583) (lf 97318524477583)) (node (lf 16846151899) (lf 6493992588950267789338) (lf 16846151899) (lf 16846151899)) (lf 70927023808577) (lf 1008913530458210348))) (node (node (node (lf 7379454313395251101828) (lf 131955758227542) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12953526453) (lf 1062924286097981448) (lf 12953526453) (lf 12953526453)) (node (lf 15906676901) (lf 14764703814) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 131953072652316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172895966150788) (lf 1062927584632881164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855504637150434525356) (lf 122054381387846) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251)) (node (node (lf 11745435815) (lf 974860) (lf 11745435815) (lf 11745435815)) (node (lf 14295916741) (lf 84671925010446) (lf 14295916741) (lf 14295916741)) (lf 2040053) (lf 107213658325020)) (node (node (lf 35737416605737) (lf 16577495108) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103322218709) (lf 8707745992987516633114) (lf 139103322218709) (lf 139103322218709)) (lf 3482023) (lf 1008901983371526190))) (node (node (node (lf 9961593105864873598986) (lf 1117018061242564708) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16980123821) (lf 90169080578056) (lf 16980123821) (lf 16980123821)) (node (lf 15504023721) (lf 14899216478) (lf 15504023721) (lf 15504023721)) (lf 3293521)) (node (node (lf 10671579287) (lf 1080969475228434476) (lf 10671579287) (lf 10671579287)) (node (lf 1794253) (lf 90164651393036) (lf 1794253) (lf 1794253)) (lf 9372026984762366017742) (lf 13087408152)) (node (node (lf 92919941079177) (lf 135804584968204) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134423) (lf 120955809267726) (lf 14430134423) (lf 14430134423)) (lf 17114816699) (lf 131954482855966)) (node (node (lf 7084346957107568115856) (lf 2023552) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 105785658228184424664121374) (lf 122056797306916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244303) (lf 1135006071473012788))))) (node (node (node (node (node (lf 548871) (lf 131953878720570) (lf 548871) (lf 548871)) (node (lf 8855301943827363070096) (lf 135801497763888) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 140202699579551) (lf 792723699068698660) (lf 140202699579551) (lf 140202699579551)) (lf 3375385)) (node (node (lf 7600842271574581174410) (lf 1117019164512288870) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 138550948823212) (lf 8781388844198808289288) (lf 138550948823212) (lf 138550948823212)) (node (lf 15503794345) (lf 8117450194722365145136) (lf 15503794345) (lf 15503794345)) (lf 3408215)) (node (node (lf 14966579351) (lf 1135039059170656302) (lf 14966579351) (lf 14966579351)) (node (lf 1925327) (lf 1071946878649925644) (lf 1925327) (lf 1925327)) (lf 9372022478413690945710) (lf 107213659177000)) (node (node (lf 97318121808009) (lf 130849870561292) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430150857) (lf 7231916388498450808846) (lf 14430150857) (lf 14430150857)) (lf 70926889492573) (lf 878296496611885096))) (node (node (node (lf 1597603) (lf 1116998270033264704) (lf 1597603) (lf 1597603)) (node (lf 12416622757) (lf 120952453644339) (lf 12416622757) (lf 12416622757)) (node (lf 1843423) (lf 1062939679261327396) (lf 1843423) (lf 1843423)) (lf 3375401)) (node (node (lf 12080791684) (lf 16107307032) (lf 12080791684) (lf 12080791684)) (node (lf 12819226783) (lf 882780298453483528) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 8781650074967428808752) (lf 7449976939) (lf 7449976939)) (lf 3539301)) (node (node (lf 123158188507280) (lf 1144052859924365436) (lf 123158188507280) (lf 123158188507280)) (node (lf 5436465167) (lf 1062946276330831884) (lf 5436465167) (lf 5436465167)) (lf 8121131109) (lf 123158389719136)) (node (node (lf 15906250925) (lf 12013830180) (lf 15906250925) (lf 15906250925)) (node (lf 6376104027) (lf 78073916080142) (lf 6376104027) (lf 6376104027)) (lf 115457101795695841518534718) (lf 1116985075893731368))) (node (node (node (lf 10134560903) (lf 136352864755832) (lf 10134560903) (lf 10134560903)) (node (lf 2023591) (lf 1112518865097424988) (lf 2023591) (lf 2023591)) (node (lf 64328208785445) (lf 122057602613296) (lf 64328208785445) (lf 64328208785445)) (lf 3408183)) (node (node (lf 14429642887) (lf 138554572406908) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 999873892657643528) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517228) (lf 120952453726278) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3309935)) (node (node (lf 10773348927599370633253) (lf 990866690986631176) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 5839167571) (lf 8590589964) (lf 5839167571) (lf 5839167571)) (lf 974951) (lf 105562444922904)) (node (node (lf 131403384938639) (lf 1062939679999754276) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555817045) (lf 10335420442) (lf 53332555817045) (lf 53332555817045)) (lf 70926620958785) (lf 1135001673426501676))) (node (node (node (lf 122891) (lf 1026943873429831776) (lf 122891) (lf 122891)) (node (lf 11585104751532957909018) (lf 6493893499862860808200) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307497435301) (lf 14764703824) (lf 130307497435301) (lf 130307497435301)) (lf 3293509)) (node (node (lf 981886983751221386) (lf 138551887888412) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768159698950) (lf 792718200033984524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 1062970465587003472) (lf 61030076833839) (lf 61030076833839)) (lf 3195259)) (node (node (lf 26940786663461) (lf 107764152565772) (lf 26940786663461) (lf 26940786663461)) (node (lf 1810645) (lf 6493992582353198022670) (lf 1810645) (lf 1810645)) (lf 8523833451) (lf 123158389325852)) (node (node (lf 97318524526737) (lf 974928) (lf 97318524526737) (lf 97318524526737)) (node (lf 1135028616763703500) (lf 84670985846810) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3211529) (lf 131954482987054)))) (node (node (node (node (lf 1204357) (lf 109964048818240) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 990888683031461936) (lf 417827) (lf 417827)) (node (lf 9371954918371161129118) (lf 8707655926492527198244) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490073)) (node (node (lf 11879456911) (lf 136355549110392) (lf 11879456911) (lf 11879456911)) (node (lf 4362592287) (lf 9127378952) (lf 4362592287) (lf 4362592287)) (node (lf 16711983305) (lf 96762392526896) (lf 16711983305) (lf 16711983305)) (lf 3539287)) (node (node (lf 122606218076311) (lf 1144046259633373248) (lf 122606218076311) (lf 122606218076311)) (node (lf 1925339) (lf 573452) (lf 1925339) (lf 1925339)) (lf 16175177905) (lf 107214061830190)) (node (node (lf 11342749833) (lf 9529876494) (lf 11342749833) (lf 11342749833)) (node (lf 16711868617) (lf 8191147080333092323342) (lf 16711868617) (lf 16711868617)) (lf 16980599005) (lf 864783496760524840))) (node (node (node (lf 13221568645) (lf 1144019867797536832) (lf 13221568645) (lf 13221568645)) (node (lf 16443154597) (lf 122052099489843) (lf 16443154597) (lf 16443154597)) (node (lf 7181475939) (lf 8707854084876131860516) (lf 7181475939) (lf 7181475939)) (lf 3506473)) (node (node (lf 116560313335940) (lf 109962706681900) (lf 116560313335940) (lf 116560313335940)) (node (lf 70922862583857) (lf 990866690986786824) (lf 70922862583857) (lf 70922862583857)) (node (lf 8255299691) (lf 999906875724578884) (lf 8255299691) (lf 8255299691)) (lf 3457383)) (node (node (lf 15235063971) (lf 693629112828510216) (lf 15235063971) (lf 15235063971)) (node (lf 7449862223) (lf 999906875724562444) (lf 7449862223) (lf 7449862223)) (lf 8389566549) (lf 126456924602470)) (node (node (lf 26941189316623) (lf 1112496871106445348) (lf 26941189316623) (lf 26941189316623)) (node (lf 8255168603) (lf 8191345238716696985614) (lf 8255168603) (lf 8255168603)) (lf 1148555360443678910) (lf 1144021519011135528))) (node (node (node (lf 1122313) (lf 139651399639166) (lf 1122313) (lf 1122313)) (node (lf 8120639541) (lf 9126903816) (lf 8120639541) (lf 8120639541)) (node (lf 15369789637) (lf 13153992772) (lf 15369789637) (lf 15369789637)) (lf 3522871)) (node (node (lf 1261038683667218440) (lf 131952938418200) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 178126521409602) (lf 738668406630367244) (lf 178126521409602) (lf 178126521409602)) (node (lf 139104396091621) (lf 8590590022) (lf 139104396091621) (lf 139104396091621)) (lf 3473779)) (node (node (lf 8412526037914533249156) (lf 78073311641612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134419) (lf 120954869743628) (lf 14430134419) (lf 14430134419)) (lf 2023655) (lf 123154631229464)) (node (node (lf 1071953480082833550) (lf 90168544387108) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68725987057749) (lf 792718201510559770) (lf 68725987057749) (lf 68725987057749)) (lf 3162371) (lf 878304193596047406))) (node (node (node (lf 147336437276682) (lf 1117015862219309152) (lf 147336437276682) (lf 147336437276682)) (node (lf 12953542837) (lf 8707502788712033533960) (lf 12953542837) (lf 12953542837)) (node (lf 61029808136231) (lf 1048656) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)) (node (node (lf 1279072873654468620) (lf 1080956280149180446) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1646729) (lf 999883785980035084) (lf 1646729) (lf 1646729)) (node (lf 13503584176538449985582) (lf 1071978764487606352) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359103)) (node (node (lf 26940786647049) (lf 7986528268) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832804037) (lf 8117306060842591354894) (lf 14832804037) (lf 14832804037)) (lf 114248139091603012690067514) (lf 138551552344092)) (node (node (lf 106114751783057) (lf 16577691740) (lf 106114751783057) (lf 106114751783057)) (node (lf 53332690034719) (lf 1071941381092147226) (lf 53332690034719) (lf 53332690034719)) (lf 3195149) (lf 1135014320159031342)))) (node (node (node (node (lf 1204359) (lf 1008911878976176192) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 107764152582212) (lf 1466531) (lf 1466531)) (node (lf 53332690051153) (lf 8707745998485074772004) (lf 53332690051153) (lf 53332690051153)) (lf 3391773)) (node (node (lf 1812127763) (lf 139654083887115) (lf 1812127763) (lf 1812127763)) (node (lf 8523341883) (lf 129751499767816) (lf 8523341883) (lf 8523341883)) (node (lf 16712081577) (lf 1071953475719970864) (lf 16712081577) (lf 16712081577)) (lf 3162463)) (node (node (lf 12953313425) (lf 1135030264822464608) (lf 12953313425) (lf 12953313425)) (node (lf 14832738501) (lf 15838576652) (lf 14832738501) (lf 14832738501)) (lf 811091) (lf 105562781081664)) (node (node (lf 6789194545579406164104) (lf 78073312182286) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16711950537) (lf 8117450176030667472910) (lf 16711950537) (lf 16711950537)) (lf 16980484317) (lf 954870334661230632))) (node (node (node (lf 1105927) (lf 123158725681248) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123072213014) (lf 8590909510) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8634112179769926238370) (lf 8781650068370359042084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178801)) (node (node (lf 2080579607) (lf 131953878761530) (lf 2080579607) (lf 2080579607)) (node (lf 12953575601) (lf 1071931485487497224) (lf 12953575601) (lf 12953575601)) (node (lf 16846266603) (lf 990899676335702084) (lf 16846266603) (lf 16846266603)) (lf 3441003)) (node (node (lf 55528088969251) (lf 16577003528) (lf 55528088969251) (lf 55528088969251)) (node (lf 14966972559) (lf 120952453644300) (lf 14966972559) (lf 14966972559)) (lf 16980582645) (lf 136349106503691)) (node (node (lf 61027123585039) (lf 90167940087844) (lf 61027123585039) (lf 61027123585039)) (node (lf 16846135515) (lf 1062927585975828494) (lf 16846135515) (lf 16846135515)) (lf 70927023841377) (lf 109962706640940))) (node (node (node (lf 110512261177481) (lf 1008923973604081750) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825541145) (lf 74772159496200) (lf 3825541145) (lf 3825541145)) (node (lf 125909316706469) (lf 130855037943876) (lf 125909316706469) (lf 125909316706469)) (lf 3506491)) (node (node (lf 17044376608787) (lf 139654083887128) (lf 17044376608787) (lf 17044376608787)) (node (lf 7822338331541218279556) (lf 78070023307276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127590573) (lf 120954869743686) (lf 139104127590573) (lf 139104127590573)) (lf 3375481)) (node (node (lf 3154452519) (lf 90167939727372) (lf 3154452519) (lf 3154452519)) (node (lf 64327672045637) (lf 1071986461069115404) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710259515448) (lf 136352529055768)) (node (node (lf 26941189365801) (lf 13153894451) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441861204) (lf 882790194058133530) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3326211) (lf 109964250431534))) (node (node (node (lf 9961448981879698046982) (lf 1144037459983581280) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16980074669) (lf 7231817306008113594376) (lf 16980074669) (lf 16980074669)) (node (lf 16040911015) (lf 14764998748) (lf 16040911015) (lf 16040911015)) (lf 3178833)) (node (node (lf 52228882882575) (lf 1080966176425066536) (lf 52228882882575) (lf 52228882882575)) (node (lf 12175328519692063621130) (lf 11006148620) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735759) (lf 8781713149551467921500) (lf 140203907735759) (lf 140203907735759)) (lf 3309953)) (node (node (lf 10920724715757726105608) (lf 135804450734092) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12618104422856248672278) (lf 107761669537806) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980598971) (lf 1008893187278503966)) (node (node (lf 132503030833297) (lf 15839158380) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451359) (lf 11006427172) (lf 69825364451359) (lf 69825364451359)) (lf 3326221) (lf 1008905281906409524)))) (node (node (node (node (lf 1335435) (lf 1035933476740448320) (lf 1335435) (lf 1335435)) (node (lf 11363716797751741530148) (lf 107760126132292) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1585320401457348688) (lf 1071946878650204196) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359011)) (node (node (lf 1728659) (lf 1144050654123114616) (lf 1728659) (lf 1728659)) (node (lf 12953575599) (lf 792708306576998408) (lf 12953575599) (lf 12953575599)) (node (lf 1080990369708572840) (lf 8191345257408394657840) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3539297)) (node (node (lf 12886196368) (lf 1117024664016584800) (lf 12886196368) (lf 12886196368)) (node (lf 1695823) (lf 96761721257996) (lf 1695823) (lf 1695823)) (lf 2056403) (lf 13423370384)) (node (node (lf 59926672416781) (lf 84667093377050) (lf 59926672416781) (lf 59926672416781)) (node (lf 136353804878024) (lf 990869989521670158) (lf 136353804878024) (lf 136353804878024)) (lf 70927023726687) (lf 1026927928699289640))) (node (node (node (lf 1543626759) (lf 126457260564582) (lf 1543626759) (lf 1543626759)) (node (lf 1466535) (lf 135804450734160) (lf 1466535) (lf 1466535)) (node (lf 55531981545509) (lf 107763951239216) (lf 55531981545509) (lf 55531981545509)) (lf 3375413)) (node (node (lf 10671546515) (lf 138551888052348) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 8781641045777941495816) (lf 1597507) (lf 1597507)) (node (lf 59930565189677) (lf 8191345268403510935620) (lf 59930565189677) (lf 59930565189677)) (lf 3309933)) (node (node (lf 55528894341157) (lf 98415418064904) (lf 55528894341157) (lf 55528894341157)) (node (lf 184724396580942) (lf 8590508044) (lf 184724396580942) (lf 184724396580942)) (lf 16980549813) (lf 138551552508028)) (node (node (lf 131403519221927) (lf 1112510065246175268) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967070875) (lf 738675005982015514) (lf 14967070875) (lf 14967070875)) (lf 70927023611969) (lf 131952939196460))) (node (node (node (lf 900812293645844612) (lf 1117010368419266646) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953526441) (lf 1071931485486940168) (lf 12953526441) (lf 12953526441)) (node (lf 16443547845) (lf 14898937926) (lf 16443547845) (lf 16443547845)) (lf 3178821)) (node (node (lf 85232590957988797898440714) (lf 131953878056988) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12027736550504854511682) (lf 1071934784021839884) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9298240007368015970476) (lf 1071986461069115462) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3473785)) (node (node (lf 15503515811) (lf 2023436) (lf 15503515811) (lf 15503515811)) (node (lf 1745107) (lf 7231817309306648477710) (lf 1745107) (lf 1745107)) (lf 2039993) (lf 105562444922908)) (node (node (lf 1369121227842879528) (lf 573491) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9298167940976811344076) (lf 882790197950447642) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3514795) (lf 1008913530592428078))) (node (node (node (lf 96217938927759) (lf 1117018065000661092) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980025517) (lf 6493992579054663139336) (lf 16980025517) (lf 16980025517)) (node (lf 16712081639) (lf 15838740588) (lf 16712081639) (lf 16712081639)) (lf 3342673)) (node (node (lf 10671579279) (lf 131954818514988) (lf 10671579279) (lf 10671579279)) (node (lf 1925325) (lf 90165322481676) (lf 1925325) (lf 1925325)) (lf 9372026984762366017710) (lf 13087408156)) (node (node (lf 11342766245) (lf 129749620252684) (lf 11342766245) (lf 11342766245)) (node (lf 14967038103) (lf 122055320911886) (lf 14967038103) (lf 14967038103)) (lf 16846119099) (lf 1116999920575774750)) (node (node (lf 8855301943827497320616) (lf 882803945067020336) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 140202833862871) (lf 129753378816036) (lf 140202833862871) (lf 140202833862871)) (lf 3326223) (lf 878307492936286266))))))
set_option maxRecDepth 524288 in
private def p22425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c12c85590dc2177c307880f0716204c31fc0b901990fc60bb83f10e7a170c38b462d8d9218b21f8c06b03ee0fc404942938f66170c3e3421f802a04743998015043e04746b5870c843f05dc31f821f023a005210fc2a10d3e096c2a1873d0e2614942b2829304ca087c328469f80da196e10a857d04d918fe31f80148c8b09e4053463f823a1bea2edc2370c8a087e2f180cf8dae156200ac177043e00543cd874f0f76096406787770bb61a7c6b28d6b0fba055c43985250d3e150c13c82710ffa200c10582930c7e08822edc01d001a176a067cd6910ee09f46ac4015843e05dc2e085bb0cb6033c00a88a304fa1f2a067c7ab04fa1e1200ac65b02ee170410f854304b200543e38d650eb207d46b587ed02ae1b6c3848765019e181c2f18645046e0a4c138880a8ecb082c13c87fc8e1301ac02780930e791b6e05c80b710c2216c3c040158cb6087c00a827d0f7d005632d82a10a9a15c42d78d5d02ee154c00a839d04bb14f40f3c5090b31005632d82a10a9a15c42d7821f1aba01ac00a800d03ce1b6c29e83870b32017c13e850b01261c220f3c2a10a9a084c12e81e68db7007400680ac8cb705dc10f801d001a1a7c2edcd53014d087e0bb87651ab2087c215c82f0b8e21da10fc1770eca1a7c6ae857108561e6c40b886b03ba09642a1821f0fee14fc2cc8275099e200c432828b0a4e176a2ecc65b0dba1b6a215c1770d3e06642e388230f1e10ac10f87f2885709642b8854d0a860c4418482130a7e166425e84cf0f6e206c29385590db21764351844b085610b4291881f09e616bc2d6876d85560dec20547659aba05dc6b18d690eca17046a8876c8ecb05dc6b18d5d1ad235443b24777817202dc42b885b0eed35a645188770b6a21ca451c5c10b76228a6a8cd651aa235a42e08d6b0fda0aec6b34d6b80d607c46ab4d6980d60aec6b38d570fb9359e03681d7188a2f140748b0a9acb21ac2e088929ac7003400e827b014d358629f80ac9abf007400680a69abb0c44180836707c1176e159865b0bb61b6c2ac4d5b8e721b826acc5bb0b7a205a6abc4f9039d355631686c90dbd354e13d827f0f66171c3dd4d518f3617043d547fd8fee17043fe421f84b2150c105852b0276156410f8d4f8c821b6234fc69f10e6170c40b469f8b82171c415441f8c22107c2f0869e9a9b0d9c057485b8556216a3e1c2b30f860342305c6dd0c15216e036806b018a216a345c68b0d5f1b243574d3f9a7e03326a4c6eb0c111b2e2f186cb0a3534fe30486418dd61902682c57d0b6122162f18645046d21f637886a883cf007c00a85af0b6213e4279837f03cd210e0668827846e345430347e9819a0acc3e1c60b0dba196a3d3c521049105e612b81788c1b007400a837f0907041c06443f1802a003438241e782c609220bbc1e702ee0c4c184860d07e2143444785010906210a39cc5df0c1d18363f487e5092a1f521f8c1e703aa0fc43d3888f02ae211c245887d0e7207dc0fd87c3104e04f4128860c90b7101c08a4729842a1ca23c9c2150a9a15f4291462b97ee068463043f187e212543c981e707e21254244862b0e95214e11e85228f6f206c09e87b28c57055c0ea82570e3a20e40fb81fb0f6e203c09e860d851a05d431585db0cb60aca1f8c7a307e20e5442143f190a6210c2a5839709060e3c43588850ea6216c2a380b90c1a178c3428d0907d60fcc1f8877b11320aac2d9460d84ae177630380cc82f305e431685dd0c1a03420f3c1e71a911cb65f98c4903422c2a394c57d1a0907be0d58279029d079e0358015001a1ca469f417780d607bc27281e71a92142427a8177009e024c38e806b009e024c24a873882ef05dc0358015001a1ce4394c0930e0b0bbc02f417780d600540068489092a017c04987050e521cb42a3806b0126056467c86a90bc6189c0bb82570df505de035809302ee04cc09e81ab0e11352600a800d1a9a017c0358d489a9b01ac1778d489a971aa437886069a93024c39941e783de139428687a3111e210c0ea8483091e221443d87530a8e056412b8cf90e661aa40f385e30f7e189c6a3c13d02e9351635486f10c4d350e2df882283df01ac0e781ef03e634fe39c84950e3907be03581cf111e210c2a5839710d634fc41181ef0e65350637886849a7f17142df889311320aa40e8c5710b5d073e0e7824303a134f621481289a7704b40b14d398772038a491c90b124616e44924d3786de0f8269ac2a10b611af635e86638daa198a0ddc1bb046e18cc44fc6dd0c9121be44f886f0b7e209a699c06b010934c60cd80710c73077c2f786e90c71175603885f10baa198c1684d2f8be634b636286929a570b0422282d09a5312cc18a4d278cce189634c86249a4b0eec2914d238366346a690c3bf0629188e311807180ca01c268fc16f1a3b00f40294d1b80ce01ea02ec19300b934661bb851b0d0e345e37586cc8cd71b94335463f846e18fc68ac6f10c89344e14f81d29a23010c03d4d07855615c46834d0f8bda17e637285f88c271b943094d0d8d7e1a642fa4623828617c436a86228d371a7434d4d0b8516099610682649a130d1c1bb4d078a9a10042d84d05854a09b2681c339011134062a684fb19ff058423c4cfd885a112a125c24b041604fc10f4cfb83220604124491b8a8e152448d4cf9885a11c22aac5430aa9) (ReplayFast.packedGroup 6 0x153c67f44798a9e11e2125c535049510de164843685ab0b1416a42dd858a0b7216dc2c505b50b6616282d88263085c098408780d6021a041c06b01050e0e2a8838290170ce44054747858a1d1a449c5431235223e1a983e0911317842f3487b885221ea403c3b7100d21ee18b8d36810b023c03584291a7a0d9c15e81210e7a01340de808510ef0be418283e090e706f469d486f837a0922363c6990d8d2196227845f0a452186162836305b9216e2cf84ee8e9f0cdc1d984250e9d215e15e882e80c70244177806280f7010c03382c30bce17ec336805100a601e403d82e101720a64429c157085517560d084450ba9213e03385fb00f2212e0788120905f011c4174847856e070c102483d88d6127a41cc3630735204e0328812905f0124124481f903e02a2415c4a709dd10ae029805104ae10aa411c4390995207e00b8058903735140ba48178d7a13122f5c6590bd5204e1a086790bde01ba031c19300c301840058062901f08dc28d8d170c8d054e0c682488297054c008814a901701ac02681c70109201e1da85228f8f1f1c194832b19dd200e177805a8ffb0654124464f846e197432745df858a0c5c176802f0bbd1fde03583bf02221fda362c5e70bdf1ba42f74693903220c42dd88288ccb1a4c36286648fef038c00b80828fe715ec2d847ed805601623d8c7870f6a076c3d8421b843602b23f4c461029d1ab636e86ac8c7b196431e46cd8d9a146a3f2c0190299187634e861c8fbb1a4433c46bb8d761ba433c46898dba1a223eac15d03991c361d9870c8fa312ec25c85228f970b1401782eb05b11f1e3df8ccd065e33223dfc3250646336a340cd490d011eee2d5840e8f6f0c543d9c2c90a4517de32c85f68d231ba434847ab8766103a3d1c06d013a34e23cdc06b008a022c041478f85e61dea3c2c5510a9a104a35fc5510a9a102231dc32106460c9420a82fd05f21e3c31d841d196a338c51c8cdd146a042c207840b0b560dfc35f804d0eb3092415c81228d7f28d451c830105f202240e384fb09f20924174855f07460b4c24d463b8f1e1d641908323064a0bcc20a82fd06020be43c28cb1195e32cc65a8b290216103c20585ab06fe1e6c0418089011e06b4641819f00e217d434c86bf0c76131c2e281e08f37285c50c800b003200dc022804d154e09243cd8c83011e0af4093479b833e01c42fa85ef0d321ba435f85e7098a014c21c816502de304c113814e8f1f0c841938b95174e0c5c20e8b9e8f0b0c5c1908c5c8f0300bc02f477b8eca01c23bbc36b01511dd61b5809d006602a23b6c219042e00a23b2cd0d098d1d7e0b781408eb30c6c18c8321195a0c8420e8cb48ea71a6431d474f8216102a3a5c19500bd1d1e01983170bbd1cf6082810904911cce0ac8cf88e3b1a6435f4411806a0b6a206c411060a103238bc307061e102a389c54d054a34122d8c54d0b611c3621283e48e13178433c46fb80e21bbe19f86db8bee196433f46a988520f922f4c6d50bd11a7e37486ba8d0b125c1d04267841a03641334661841a099a328c6f10ddd183e1d880f501b9178e1ee80708bc31ba433045df86c60b5a2adc6130bd9135e03782cf07bb17dc32c8668862319bc36a85fc81a31bc432840578a86156a00fc01500d6007c1888497084e135c2ef81f90126013c02b884707ba203c3a5848d0a8616f412a80b71072213c068868502f213cc30387d509ca20f42f1815b0d5233e22efc71d002a126418844d7823a126438e43dd901e211c3ba85bd1a0e213a189c5df0c1e0332188c01f1ac6208c0f38393111e16f444c853d07ba15c42cc854d06260c0400e800d06be029c13f84dd04260c26226852284bb02f41a383788377353c0dd41eb9a7e06ea00fc25d1ac6135c184801504ba358c2f0854b0a6e12140108313003e124421b806b06221404154815d039607ac39943f1841a0a5406c854304b602dc1f8435b86b6148a12ec25d0a7a005424b84990745097600a8499092e09742a883a084bb09746af43118ae216bc34f885284bb0084189801f002a12342408437092e0c44180821304f609742b885230d3e14242cc835b07c11a7e2b88311061205e43b685ae8d0b0aa427c815d03a5190e15485008bc321ac44785c71045097612e886e89af21ac6a18898843f150c2948d090ab2087c342442b82ea08dc68a862687e303ec11b889f0c3509766ac842a8443178432141bb841608820bcc54d0ae216b20bbc6eb0d0100560bc8015003a00340bb825d015105de0bb81bb002a16d400e800d01520e4442541bb9ac606ea12ec391109d06ee0bc801502ee079c1c881bb0b7a213a0f3c01d001a02a20ddc391101d05e600a801d001a05e41f88177002a05e40f384270ae2153469a85b10b5a0a2415282ab055213943bd87a30ea602dc12d854300da097429d859909ae07fc34f88070fca08340ab81db03762f1407a8c468d3f1f443d98d670ebd09762a188070fca21ec10681570a4e176a0f3c5710a9a00740068429084e16b412e8d6103cd0fc61ee80a88527056c421421f8de21b5a0bcc21f02f1033e2a180ce82f305dc0bc88930b86208a0bcc17707e20a4c34f87ab0eb21b6c415825903ba05e4384873d03e61fb414687e882f31bec36d81788df701ac0aa815902ae22243f684f30552074a34fc01502ee150c2e185250f1e)) (q (ReplayFast.packedGroup 6 0x107419e4dfb808601e26fcc58307bd37de33585e91b65145e356868908e2145c1bb47178e2e102415585ae9beb00f42f3866d00a2014c1718257103537ce3318df18cf61b326f7caa70d6d36ce01e83a71b6518a60ba86290895376e0478dda9ad314346b44d4b819a352c35b4d539aa6112a6f6c30f09b918a634c86289bd7374c19f4cdb99b617926f4c1030fed379e2a5849c9bcb116c3e34de3831206941034de18ba617c26efc45b1a69377619b810b0105376e08581249baf0c9c6eb833e8bff17fc33f4dd98c8e19da6ebc6770bf21eea6eac6770679374e2f5867e9ba300242e886009b9f19bc33d4dcd898a372e68680708db71b6c0384dc9875a0bda378c10b0de134860858d209b8f023c37881c50e7a0af40c281fc9b2b36541bb46378bf218da6e2c01700bd370e25985029b8300140294d9985d23662693c36b0159050e69381429113347c22288889b7f0ef41dd84529b7b0ef418a4dbb888a0b326dcc043065a01e26dbcdb5059d36ce1d583a905c2014405c8db29b6b0d4c0544db3859e0b4417082e306ae10b468c406185de01826cbc2e91b2d36c617487469b5f06cc03e4d238666348a231c353059d0a962be82a50b5d114e22984630a4510d6078807c82bf057c21a81309b5b108c1ef47fd894e13123dbc1830ff9162e2c58d7b0f6d36ae197864690df020c4378d329b53071c0e482489b4f0d846bd486f854e21ba6d2c337062933e667c85e69b4717dc0384da185ae0b6422788469b3f0b8c172832906ed3676025804d049134de18c8d368c9b1a0c326481b82b2206c35b4177868e0ddc1ac81770d0d366e18c8c129b330c646cbc36b05ad3656327868e9b2700ac02f4d9186f60d42687c0791a1e01ba6c7c36305ad32be259806d195d34de2338d369b1b00e402843dd87ba01ba6c5c41907ad36260cd80709abb357448d4d87866203d403e4d8581e21b9a6c1c0a70a8202a26c0c10b066e1e6a6bfc08b0672202c39e879a8f7f0ce43df4d7d80e20f761ee82d09abb35742fd4d7b896e12d42914d7985c606b423585009aef160c1eb4d75858a0c6418a4d7382ca014a6a8c3311aa135c6011814c9ac3358468e40b18622246a055c0b1001e02aa6b7c19b02de35b603886c500a535a604786f1038a202c08481050e7a33ec15e82049acf10b40ac84710a661aac34c844a9acb03fc3fb435b86361164226880707ca0f842c5835a9a6f12cc0d28d369ac7066c68f8d618d8a01c26aec5ef00e135662f085e91a2334440384d538c221a9a3bbc0330eed354607a80789a9f022c02282ed00b51d2e0d2874a86131164184464b88961a943254d4985f20c1c26e4d458d5e187a6a1c03308b634e269fc0830096092269cc2e905b134de28584dc96530ccc5944d358966142426e4d21866e103a68bccef096e12d4423c35d06d2148a06fc3ad01bd1d2e016850b0122061c423874b040d34562fb806e9a233474684c13d05a1341622e814c9a07143c22e84dc982700bc1b58c1299ff19b467cc5ef00dd33be18c850f08b6137205fc0bf018600a266dc5f900f132ce0b282049963161c2654caf866a3482609c2eb05ad2f162c384c6911322241684b298072348a228c12f08a12a9e35186aa9433109c2054a178a0e1034235837105cd11a601982dc88af115c234852290c303dc327485785da01823fbc09d01c51f1e18b803310c11efe04781c51a651eee01c80788e97215c02c4733833e01c2228c4510def11d421b46f1811e071419c80868dd700e468d46e9813a02a2373c2ad02451b960c7805e8dbb06cc48d460f81ea183c00180788dab008c05346d3894e06cc27746d1807217b42fc8d1a89af019426b46cf8642204a366c3210681175616085d48d9300ac3a546c3866a1eea12ec54904b9183e034860e8d6f151c39946b58a8e33e2239c54708e511c62a38470859f0b0416742cd85820b32168c2c105a10dde2a483768d3b152468445578a86155a2acc5430ab10de62a483788b4b15142d245a78a8a169a173c2c305cd037e03480de85bf0b0c16f42e585860b92171c2c305c5037603480dc80fb019c03e422584160892111c20b044501de033807680f3019c03c42e185860b82037c06500dd01ce03280728cb319643e3465d866e1fda32cc3210f7d180e32e86028c6b197431a46118cba1842302c6dd0c09175e32c85d68bff19642ff456f8dd215ba17bc6e905ed002637480088c431ba4310468d8d3a1a32341c69d0d051a9636486a48d471bac36645d18dd6174234cc6eb0d45194e37586528c2f1bac30b44b18de212c2095c6f10255026637880988d2f1a6437b45d38daa174a337c6d50cdd191e37286468b9f1b942e746758dca1b0a339c6e50d2d15be373856e8a371b4c28d464d8da2146a325c6cf0a3512c635a84b08c931adc25842f78cea0bda323c67305ed08de32682368c3f192c11b46058c9208da300c647046d04ae30f812a8133180404c46038c0a02622e8c603013100262e880088baf175c00445d38ba600222e7c5cf0011246e19680671a2107462a681d088230b1420848a38a9a34d244fc06d1a71039603680e481c301b407040e780da039a040c06b010122660358d02811301ac04445ad8a9a16b2136c21504d916be2a685ae81c701b40714351858e0d4216bc2c505ad16ce2a685b28a6b) (q (ReplayFast.packedGroup 6 0x41407f8d651bd20274751830b05fa0c3c1d283c3078213842c1859304ea284c4f58ebf0412362449589a50a4600c40978e130051284e5068a13082e3a0433c869107ae0d4c0554ebf8bde19e474089f09c1f19e47404da79b4e0f9a082c1051c1d3af6377806e9d770cdc0858086820b143c0824eb7844e052a69fc73d1a7d3ab633d8e809bcf15440628248925b153c6f34105811e0824061892d1d5a0412496c08f12530aec08f41059c3a08240e082bb020a03fc1038cfb1252037c49640c3838a0ce42598e3509c6140c100808701860aac67d4ead8636165c2ec84db061e10e41f283e7082a0d4c16686630cf627e473d89e29d3f0c943844e4b8b9e1792710c31b0b2e1c3242dc32f10b5144e28986cc9c233a9c33b4e0f8466263a6fdc22b029536861748da09bc705e474f446581d211926f0c3251bf9365e29385589b2300ac70d4d038a1e378a517c1a51a05026610880988c070844301412b841e04aa2e8c2110ba1277e1968e20844714ac11149a18066365a127c24f1c1d267e19c8e1092970eec6c84817902e0b42228c4b908a124f618384de8e13144c1a045d9863617622e9c0910576081a289c70905a108ce4ef823313c510d621a87f689af0ee41f24233841e019c16082110086002433685d30bfa173c33b865f065a135c11985131bf60b3c72a8e4b05c105166c4819b0bea18940a248038056200a2adc0e11c3620ba06fc0e91c2a156c06f44d789ae24f407482c100ce084410789e312960b3c1a983d11caa19e400480431d75252e0338211041e197c33185cf0cf6010c740899f013a3ab4517493d81d20b040338211041e24f42e785ed0bca197c33b8071059e0b441e88e551342250404e8db700a600c409e89b2927b010c01c893c89af0b0403384d71bc201bc01c85ed0bde250430986791d02037c4a58de9125d135e75b82c109ae01bc1a985ed0c26037c75dc99f1d7300ac37440df8422083406f4eb78582019c0218de18422083c6f0806e8c87190c27e4eb5884a0f82741c0311d053ace2c184ca828b083c1058144911f223c1674eb18582135a757c3270582019c108820f00720d042eb867e8ebf083c105875e9b5b0c8473c4101876636b2070c26902020382756c103077e038a755c1b31a61016e022808b00b5017601782ed00b901563628054909f00e442747b3858e1eca713ce270d993aa60b78e869d4f0b0c1d383290c8d34e60198d389bd30efc6f44ea588b60b520a1c14305a136ae19880788a0b0e9c6d544ff8a0a0c1c27f4ea3813a0382750c37f08153a7e2d9871305420a1274ec3f301a5155e12c855684cb15ac1324e9b8456054274cc1a117f13a5e15485b29d2b0a8c1364e938cfa0d0a232c3ad08ca156c0394cf9807233e40294e91807e01043024d79865a35e2319c6050c6606e22ecc59709bd0ace2ec82b28e4b1c9c392802883bf077c12881e09d1f016c24c80588b2b165429140dd82de066c0f14097812e02dc06e4e538662394a31bc63703bd1f763ee83da9bb3376419e4e8d85420cdc2d944e3838a138a460c59f11811f9600587e49d170cac73c4e89821233ea6e9c32700720d046e980529d0f1b346e98d1c9d0b0aec09440a1814203f40714e8384560522232c0e901b9115623284550a453a0620b8323068518ee1a0863b068933161928323198937b617e8dec9cff00bc16d4223849e088a73ec159085a11ca73dc3250685199619686648c97129c257864a8de71bcc2d24d79808617e43358d791a35389e35d84c4954f10b42558aa70d69199633585f90086199403c83711c4d133618d830f099a0f9a73cc03d05c539de2c184c29ceb067c3c74e7388ba136a68ac3db1a2a1a52118c00d05ad034e05e869c8197034c11880ca9ce3183c2f64e6f86423912736c039064e0144704c5e91c1139ae01c83270bda17c42fc85e91a3601e40298051016e0a640ab8257108539a601c83271bd737ac0284e67807a0142732c32b05c1398e0ba8d559aaa1562730c34706b1397e2f786790689203e0ac842d101d39762ac86990db1396e19283409cb300c40568023029d395e19686649cab0c9c19f4e5381ea1eea728c31705a9393e20082ab0b6539362a1825b016e181216ec457006a0b7266dc03919b6014a6a6c21304323532725c3f302ed18d631a86b29c930c9c68d4e478cee0d02307c6130bf20cc43074e458bde19e41a0444d889a201a060c0c10051390e01c80769c830c9c03e4e3f8056024a71ec327068138ee38483409c73178c1674e37861e0c1471ac54f0a9a13f2719c03900a538c601880a69c5f17e448d4e2d905e017a715c4a7064a191a714c19f098d389e078840a9c4b0e9c19182f69c4717c42f786630cf20b3c19f8353082a0f8a710c04305c50fa6429807087c70f8c17e83e89c3f167c1fe47658eca01ca70ec2bb0405199602182e087b30b3c33283d890a700e4375807900a6014414c80b703ae214a70dc229014d386601e82e09c2f1c241674e1581d201ba271c3391a65136e26d82ff09c515d61df80e48ae715cc2ba83149c27002c00c81509c23072408480869c1f14ac2ac41d1855213e40e84e0d89e616ca705c2f31c1319ec1a04e07864e0d042ff8d1a9c0b15c42d84df58be217bc3318d2b1bea0b42701c3b3066a0c52700c1a100e137fe6e786cc9bfb) (ReplayFast.packedGroup 6 0x1d7c2e646098a2221022e6cafd028a2baa075c3410cf2178416884390cf617a433b866b0cfa1a5c36382c1007a3a1c70c82e31cce05cc1ba846b10ee129c3af85cd019a3a9c304861701d614443b445cd82ca2d3c288841b10b6167c24e81db0aa6173243bcd4b05a11e161dc8b0f09ca0d0433c85e105a219ec2f486770cd600f47438e1905c6399c0b983751a950ee61a083b90f0a2cf433b82c1166e2ce47668de915d51e161a086790bc20b3c33d85e90cee19ac7438e191cce3c2c0b980b90eb31a3c27dc61101990ee61a086790bc20b44167867b0bd219dc33584e51dc62c3a18fc67b063e0d462f48d1e863f19e42f082d1059e14cc33d85e90cee19ac01e8e1905c6399c02980b9085a05cc6a980cc85473b142148b170546012c026831f064a0c841918b39167a25c44b6810b07661b0c3ac431f802e3c1c01b8e0b08520d0433c86770cf6178433585e9059e0b44029853302d60d444ab895315fa2b8c70c8069063e0d1c58183b10f0a3bea1a8c037068219ec2f4805302ca19e42f082d10872005c783804d009600640058429029e084c1dc83510f0a13ec59e4785894e2bd227dc6770cd638642a482c115e6261476b875e86a30d0433c85e1059e0d4c33b866b08520ce42288b0f1c320b8c1b8846b07360e742a584950aba157c403824906a21f4432143b9961e0d0433b866b1c320dc43a78b1485470a8c76a431f8e9e0dc470c8afc85470a8c1928321167a0c8c190831f08522ce4085874f07661e14044837f0d86071c4b68758854710a41a086790bc20b3c1688353087213ec76888771632129c57a80ff07720414050892d113e0f8c1518277142605940a98e8712e12bd6160834115ea19da43bc4fb068219e42f082cf06a619dc21482c110ee388c2538af58ebe2bac16083410cee1d7c33c85e1059e0d4c335867d0d2e1b1c7438e1906e20e742a98af50836216c2cf81db0b99388e33c85e1059e0d4c43b83eb0cee0b0457980691c4521de07f887701113b461a086790bc20b4416785330cee19ac1e284e5161e00f47438e1905c6398476886b689f70d0433b866b0cfa1b1c27d8ef116293c362af82489e1738647338f0981721a72778c429066e042c3a783b301120dc420781ad1c32166c4158b3c89f70d0433c85e105a210e4167867b0bd219dc33584e509f62ce4771c03d0c973a1c70c82e31cce02e477144fb867210a4085874f07661e14044837106fe103c36181c709f6386427c896d1de112b6256864a9e0f03fc44f418b805a062a6f3c18305de1edc6f38f058a960e82781c08b17d53c062c183e29dff03c43d14efd858219ac6d986469df70b043358647154e0b8a0a1c14317f13be6253832b0c8d3706253832b05ed050e6958445033a05bc33481430bd6370268cc35706aa346277bc68d06ed3bd615085b29dcb0d7c7724ef386ce35c2778c24902a6157c24e4eef864a0c8464b4eed835a13fa775cdf31a553ba61bd85229dcf0c8419f8d67807a0c8433c86770cf6178433585e9059e0b4473c8d6700a50c4e18986b09dcb027c4a54ee38d3a1a2c35b4ee182ca3a1a097c12f086d3b5e01e8ed69dbf05ac67e4ecd80d23b32326c3470c9a398276ec4a7098d3b6e21c82cc9db302bc01181509daf0c8433c86770cf6178433585e9059e0b4473c8e1900a614cc0ac8347154d3b567058af69d8b3b145274ed380d224ba72cc22b1cb1033e43e80ce9da31a0c3584ecf8a6633f667e86b510fa1a82762cec516211b9601682ef0dc93b361d68e2a8ccf199c38e84ca9d9711147444ec98426085c0a74cdf864a0c8466f4ec78056026c0544ec5962e2c3c19083410cf217846958af71d87063c760c0451d7f0bbc6c94e0b9a5611140ce86631c16205a744c4a7102d388e58a8b1915ca0ec47154d71845602aa69dc71d196134be715867682a705fc0a94beb808a200a329c4771a7518063298600958f0274718475f80d21d7a509c00f1ae127c601b8d730fc927ae697807293c70eb407483da93a70bf418784de925b03fc0724087834a143c22e8189125a052c1098086899b0c6c26d84cd09c126ee20b841d158d021e0478d49010e06f40e08d3f134b0af40c88206810f023c69980870402012c74440c3811e071475d899f09660ce428585030186148629085b09347069c4cec59709b51b6e36d834093371004203839c8227012c089837f1333026c064420b8636165c105898f834e17624a3c31b09b20c3c1ef493d85f224f2499c32b1c3124be191875f8762191a1e0c50f1ce506160c28eb684670eb41d38bea84130f6c178833e820b086410a80e681bf08cc4c780df0b2e041418d819900e21c344f189f10646388a06fc105033208240d480df00e217d431283c1011626943af893287830b04032820f042201c42f685cf006e03fc04183051ac9082608281a713a504161198105131d062e0c58058828b0274018822b015d04161048439028a041206fc99b01be27aa105c30f07c9041608289d2828b051422e89a48413082418d859709c20c3c354420993c6041410483c1041624ae018822b02a21fb60118e308417082c06f8999033636242fa85ef0c4a19e43af8e81125e36044d1420b8422083c10582c100ca26ec0cd8d890bea17b431285cf0ebe050401b894702ca022c3f643c1933a037c506420980d6)))) (q (q (ReplayFast.packedGroup 6 0xb4442d84c1035a172c15681fc857b023c7308c70851b023c6ee810b084e0cdc75d800b003201342e681c10292084c0f8cd3f057a376a042c0850b0e0a3433381f0869338ec63641f1840a023c042828d0cba0d240f8428d810a081403282c103420a3425382b317fa141433b8de117f10ace047810b084e0aec0934085840a021414682b30672143429084a50ce2111440b46718566021414682050693372c6c689c08567021414685d503e10a3610281d50342359c6148c1f06922a1a0f8cc29125a307a042c20503e20a347448445184a363461189b513720212146c4e503e2196425381d503422ff42cf8bf9067a106c33c867d0bc21b1c34b82d110b6110426085cb0b920a3412a82b30ab107c60318205011e042c2138ebb035a19c409381f103ca22c2338c337021606845fd8a7d0ce22fda35ec2d10d7a130a32ec58700ca0b042538e891dba11143b286b90e3a03a4282867d184a378432e8bc08a43023c0e28ebb133e38d429085029c7727a44f28d688a4314846b44dcb937226d46b449c1811e071475d89c1138635a26c6c3230db530965818c24867b106c19e4d678332023c0e2850d1c3923066f188c09ab3372c2654d2f8b0e3b72543c063150d2ece20e85871cf61aec2614b8380c629f255bc3530b062ada261c4a70985272e01c805302ca047c6ac81fc8dab153427f442b874e0f5a102c5d5040a1b545b243459a5e396a102c345040a175404886d51d0610ac19389ca90a717a442946d583121b541a249cb857638ec2868e3d1d5e19e433e86770cf6178436385f90bd20b4442984bf09d6272a4d9c023002202ba44cc5e70bf6214a215c5d517f10d162ea842b068a2e0c5b643458856081471c8353012207544d98899160601c42f786790db60d143c7841d0b8a160c15d81a3156e23f42868bb293672dec215c20500e2175404881d51ace3b5454089b3136e10ac6c68c189acf35f421c81891d892ade21483e2840b2adc0d082051d96018c6b34ecb956e3a7e0c486d583321b52742c4391d8939862148e849c47084c10a82809beb0c9c71e85ff00f92ee617a83d6956f388c10281d51daa2ee46fa8063156d388e0c481a30da92ee62728063040a075476a80711522363462d4205840a39845bd82051706111471188168ccf11143338d2a970724b45b54205840a14345bd81891d8a2e0c21c8e9e913329c45dc84e500e222645d34bb996062ee2711c2f30db5359e5fc81a114fa388c0cc8d67035a0aec0fe42058312081255bca811d962ada6fac0710baa26cc4db842b185136361968df48d8b01c43628d8c9d8b068c6fd420585763b1203bc2050332081c1018165035a01da215c333007217b42f885f90bd201e468d842b00a13bc601c805302ca07fc0d68d1b066231a203bc03900a6179409285f900ed081603880390bda17c42fc85e900a605941024eef897e0b42741c5d514f9385e70b83408dab00c4741822b0da93b5e07881249dab0c9c36d4ed180c62992762c1a3040d39860d08b649cb308ac3f64e3b8332359c0d681ff1c4705946e94d678072381a102c127040a356607881ad1c85354e0788122885702dc14c81b50855223e2f0888e80ef03c403b44eb8a8a151c2754ac784562b1a5f9c3251c7501560b780551b110c7e23584a083170114045818b1afd03ae18f80eb18851a0e214836707c5050e21483e3024609ec05540eb8d0603ac18f814317e503ae3418bf3063e03ac62d42638abe098a075c0eb0e6617c42f4819f1a3a35f471c816508720d4c72c4cdf86ce02a25f9c31f1e062a423afc3290ebd2bd610980ac903711145fc43af895e0ebc3234683863e31aa325c429024118e60b28ebe8c5f18e4399431f81d60c7c6248af50c5e192c2ea806505823bbc34183408c973bbc36d462f89ca2fcc62083498baa01941608321007a144c366864b0882206c25f86790cee19ec75382cf05ee19ac2f483490c5d2fce36d892d00e238e43c785ef06a619e41a28415079e160c1f18c9096070c9436d4af59e060c7c545481b8cbe19a433585eb1b5a34747338257027a206a4f8c6790cf635646b346838cf219dc33d85ef0bc219ac2f4806f059e0b4422084bf05ee0d241e68c410c5f3a1c6d68e6704ae05640ba83590d0618ba44cc3211be90c7e075831f033e17543998e390bde0d4c33c86cd06820d1473a84150b060f3c44c83e318352266075831f0e6617bc33c8345033e38e41a08e75079e160c20a86cd1cb617c42f485f50ea60d4c6be84391e0622641f18cd491330c8c2c1841507c62abc668810b19ae17140f081e3035a059444c800b003227c40a7827902451e160cd8c1c863f3c0c3c28cdf152e318418f834095e702e406686811cc11e1678184e50f0a2a5a4b8c1a117e525b621c8d7c925b39bc038489f83362ffa02dc02d00b521de197875e908310941d986c290570cdc08580888ce30cac3a783b306e2103c499859b0ce21b1c415422f86da08bc05640eb81d62c42325c6cd0cf219dc33d85e10cd617a4167864b05a11e1663087699d0e1b340b78d668b9b15442a6840c8773107448a40eb81d62c2a151c41d068903ae1518b1701d60c841dc8679068a2cdc20e8b3e87730c8470585e1059e0d4c6b88afc81d73b141518b171c160b041a086790cee1784167835307721e140758b19094e) (q (ReplayFast.packedGroup 6 0x1c42f8866305a210e44d141bf837e140203bc06300ed07f621c883c8327064c1a9802b0122207a0c8c085152d060605b8299108501de3298049010a01dc76a8ab481db0d2c05a83590d02033203bc0710bde19e42f685f90072021415d8c6b064e3954076807880b302740534049832201dc0c98199010a07fc0c0802b1482290c04882bb03fa016408f80170092011c1538d91049107fe0cc819301220aec08f81fd01e206b46fa41d388ba3b120c8c077010a06640c98b810303143c2e940779d3e01da087c7ed029103b620a8d528133165c18d84e080ef01dc04c80ed021e02640cc850f0576080c0d682d10cd217ac32f85f91396198c33d8a91064e395403e84151dad043e16886690bd6197c2fc8199010a0aec4e582051569026616886690bd6197c2fc819907ba0aec076810f0a1e02640c08c6701d22f1c5488de91de10606331867b0cd217ac0cc8e55030206b40ff81651c662a4c20e8a988303198c33d8e55082a0c9c32f85f91aa601f204cc50f0576263c2cb820b013212dc1428119048a1e8c136410f810a0814635410581d22fb2076c3dd05a2198c33d81990ca62dec0768b7d01d23a045ae8de916fd03b64c880998a1e0aec71184ff131e165c18d8459061e369a03bc0ed041201dc04c850f11510266042852080ef03b410484390332026428784db1bda13fc32e8077027e04e409e868b020a02743fb80e704d209cc13a8207040622d40c0819103a6121c2598e35037e13f40878e0480ef0aec103820302ca06b403b8a8915022a0c20e83271caa03a433b8a730bf210d203bc1ad007201dc02984150bca17a42fc867b1236395460c40998cce04f409c808500ca18546358a97078a0c9c04c42098872066404286710ca613fc10446718872194c0cc84ff0a1e37b415d8e23040e2df44c880e916ba027405080e119f5026616080390132014c2f385e100120d2c1674667810a2ffa32ec50f1a91194e0428b8081db0aec21c8199010a03b403785ef0cf2197410485210a1e136c2c18653027a33e45488a930cce2a62329c06f0bde19e43298a8915022a0c333c41d1ca9194e03785ef0cf217cc69685f10bd217b42fc8cf90ca6059407881ff024606b420a86eb1caa0bc41ed8c22841301bc2f786790be634b421c81991702143c26d858316fa2dec5c2841d0411197621c8199010a13fc5c0852197fe04f467c8a9681db0aec21c8199010a199c07685210c2a143c26d8ded0ce204e409e868b1bd202743fb80e701e209d40558353059e197c33486630bf217ac33d865315221974549468b902e0b04032803900a6179c2f485e1001219ec167834b0d1603a41e88e55178d1a2e6338327013119c604286150872143c0cc84db1bda0aec35e8de9013a1fdc07380f104ea02ac1a982cf0cbe19a433185f90bd619ec3298a81150619764dd8e548ca700e47218053035a05940ff461597fe04f46398c6b152e03a401c8bc900a637a42f48ead18f114860cc82bb1c4610e40428b810a1e136c6f68615027e04f44c88b7b16fa2e1420e80e916ba02743fb80a101c2039c08c8cfb0a4118565318b6d16de2dcc20e8ee716d503b621c8199010a0b0403284ff170203b409c813d18d62a5c193865c81db066415d8e23010a271c4e28a85184e30ec193850d113217841678353187a03b40ff816519b603c40a140ed864e272415d81ad0dd617e4055867704520cfc0df84150836048c0838c34813300e402985e70012336c32980bb01da026430a466783320aec7118439010a1394333867106661a2c28784db1bda1d9409c813d0f7e37a404e87f7014205e407080f119b624dc54c8a9519f6167c47c47bf858201943df881794ea03a454947bf8666194c6e98bc68ecb0ccc35e809d0fee039c078827501560d4c167865f0bf201e401c8a7c8d7b2fec0748bba8d172ffc09e8c6b1ba62a5a338cb65027a2dec5328e8716f1199e21c8199010a0b0403284ff17020ccc5ff8139027a2a5c32ec65319b63bfc5e4465986660ec407a8e1e8ca700e466d805301ae392a290c27511e913fe287899c8983165c26644bf88d63bb21a4c9df1cae36e448d815b0d6a1a2c74e41c38542140a0dfc1bf03850af610c8af4851b084c10b8148811b02345f542058cc619ec71e41c3838609220f8c5ef0cf238f20c2c04d0ca502160318205030a0ce428681f1011e071475d899f010a148425d85b109fe153c6b48a451b1a29220c2c28d030a02145818c6e851b02146404185834206640428205011e061415d81fd02ca06245448c2b1d0e30820c2c085057608140de8199011e0a344fe89fb18de31942898439030a1cf408f428d8342300a0f8c08f038a066470e41e5811e3aec0e08427021617346ee804d066e07c2042c28d057a02146c683490409021610280850312079414684be867b0964731428d810a062415e8e851d110796047810b084e3aec14681e5024d0af60428189040a01941608199051a13041a482bd097e0c8c19e86790bc23bbc71244bf98f627cc4fa8d68857b08140cc828d057a08140cc806505820c8c19e86790cee17841688439097e284c3f2892f0f7e2f2c7838c7489830814042818903320a3427286590982161c35e84391bf513061028199051a023c15e84c11cc2319a260c59f094e066420d833d0cf219f42f086c70d2e) (ReplayFast.packedGroup 6 0x1ae433a84eb0d8218f42fc81b30da6348c03e81e103be0a4400083f71d2215a43794d29897a349e10a89e49a2f1d042de873a98f3279411c892d13c1178e2fa85e30e3a0d4c78084ca880f101c15580c518f216c2684c039064e0d047038e6d1ba619dc0ab82570bf234244864d119c0e39b4743867702ae095c2fc81751a1301e43138cff853202dc4424c798a3e0e0a63acc3f033e2c322f1c5e30599311658d8c59010a31fa2aac5290aa9245e5898c4503362fea488c57b1a4904b6016812c879f24441e7491396962cb42228b008e5b1cb40ce8af6922324441ea83d1122d244648983d31221272e0758c8a913f272c5a5819d160105f644f872c825b05f40964c3b85f60c342704267852a099a040c045010111a618c8468984b0964486440f85f20bf420748e797360124570412d825a05322cac1570b2a09642948d5491cb152c2a784a091c70fe406943cf91c6239c1e788e497e703a43674beb85f214025e5ca810d7128c624483a28eb30c8401e81ff146219e433b867b0bc219ac2f482cf1c32014c1aa80b904ae1d641bb4bbb8c8638125d5c3270cbe198c2fc866b0cf62ea66dc8e5707e60cfa5c0c5790b592df61b583a28baf083c10885d6886701ac19c8d28826310cc098423b848608ec0cb4b6d9b7217fc0ff4b6399fe277a5aec4b3066a35d204fc36708523b1c04f8383133d24fe01e8a308fa31f4449f4af58cca2aee1878d78954f0ad43db436586ca0402524c2c51b7a3682493c2ff1491248e70a80e91ce124360ab81d71a8d06160c28923124e243a439c35307ad080e18b8202830b166c486417b82f621ca0bfc17f03091d7e161875e845f00c41174971833e25c20a1c36702851b4e19986d28fd300d43f44265852e0992420c10d108126660238998878306941e0407b865a01ea50bc335142d2a562208aa6856f0d5c67e4127856e049a02ec09100b90d262fc866b06912a1e17e840a95030b0c77c4a6b82de014a532c61b01f5298e0b78e32949312ec6d04a458cf20f2473d4a438bd2198c6848e3294831c747494a31864237aa501c643039527d62538e2893e70ccc6d74785833e1e1244fc19f113d0c461888e5693e313e415485ae9397066c0cf8c2e83db07b43ea490d92462434493c5bd124d24362da890c924f170c49348b58342067c60246378c6e346a1e1c3c31169085e69e821704f61a0a4e3c3531aed27164e983e4938303ac0494671927e1294338436f858201941d689c084070dbc10149c18c8e17b470a49b18bde3852088c111081d265e2a3842d1bdd25560188e9a896b12d421b493f858a0c5c7014935807236aa497cdff1b5923d601988f4842b265c10a89d88dd70c9c375421786ce02aa10ac9f7042a085a1f1c08d0091085610a82130576069c140423f834a062422e814a847b165c1f14217937227dc11f821708720b4411e89550cd217dc4e2423f88ba085e497821702ca08fc49a492f847a2554497892d136108f611c892f0db624b419189c7035a2704518823d127e20ac01b8d6c938f24d44dd89d4938b24bc0384217842e084c018814e938324fc11e8dd3132526ee0b78d30937300ac4d149a789660c6c70149a38432084c053499f85de0e6a4cec08d01d508f611e8a02932f00cc6cc89f69323069c677498f8632377a497c9d50336269a266c31908b61362120c2ef0e3d08fe74389e0847b24fc0b789b0847308f411c8241047e1332146c1a505191fa610b82130fd10a360c3828c91eb084c10c8d26800f34343fe40018002001c71548b5813a09ac0734671862e0d8c08086711ca122667668676908710e43f6444d88b2113241ec4a71c4d207e0d08b028b1701ac2c5481788c21fb6019836b05d20b6a3dfc3191a85119e23383191a71043e11580311a3a059408747a789fe2c5a0e9c18903a50f2e1e58edc8b170cdc1d984230d7e0ecc18d83671dca04042c8858a8ecb17a46f847178a8e39e2183c30708460dec38b46c58cf219dc33d86470bc237da35ec8071bf11a2e23087c68d0300f433c86770cf6178433585e905a236b4029843908d6059424e4671887239da333cd170c291976174849e8ca70cac36d461586320ba475245d38b0e130a2cac25902e9163e0178d4e8a432fd40d08b0c89ff2fcc69544cd92be256c124428d805a0a32243c0ff023d10d62a8839c87c310a4490420b8bc20b4410582ce86c3163c2ca43598a3a1e9a194c22b0501027e1b0809f015109b6115826c854f0c6c1f0426d806209b2139c5970d0509b616882cf08720d4c76c4269942636da105c43906a613320ffc321067d064e190833f0642019433c86770cf617bc2f085e91a2227c416882cf1dfa01de29983550959012603b8049032501de03b81ff0092082c54880df0d8a01c42f685f10bf219ac2f48e3304d206041968c5a8303095c01c86eb00f2055c0c042698a8e277c512420b83fe012476a420993762aec20d8ac083ff01240ff8193832638e2101c3b31d6907fe0248e3900e217c433182d10a6617a42f6866b0c2601dc0ff80df058201941018a6b132e2e745d4803d1a3a0d54028825704122eac1948ea71c3239e421780b902b20334303887d0d960ebc35a420984ae00f41f58de916c60eb40748097019a181c43e8d411b3e1a740ac89330d69080e03885ef0cf21b345bc41ff8a1e))) (q (ReplayFast.packedGroup 6 0x14b422486a50dda09c43ae878d0aca16241e983d50f3a0e4c3cb46758b861714438465380360c0c6998117011119463d685b90f5d18f62a685710f6517fe1df87d28baf175c3d64149892205222d2c5a51115175e3c885c30f51169644385c31041165640888490b86213211ac1d50a1e0f6c31b82348aaf17bc03d4555912a22442e188248a8321b444a85c11121138e1628c508843226c2de889087b70b144ee4241913616e444a422393d60f6a102c013004a02a202bc057163502ce6e9816b02e6081416782d100860c9c3668eaf125e381c33b867b0a8e1adc0d885f90cd617a477186b310c21eea058ccff0c4e05d202bc0b3016201d40248c6f00ae02c40598013004a36d41968e1684370cb44094057843602c403a80570126006c372421b999e312c610819b0bfd02c60598057002600941118241189602c46108ba71b12066c04585f50be22ac431285e91c7205bc5358353000a086c0a040b18482312c11180b300ae108404580eb097a138c61589d1139a2a2419080b103322aec61d84390e11138e02b8421011609046258d63033624b455c44218482312c1118bad16e60e3e19082bf83361b6a120c057058a0902111c057058a088c120c08f11cd088e6378b85016603ac25e821513fa117469c40b180e235f471c8d610bda17bc299816b0cd619e431e4057858a316402b8c4b0c6e02c428782230092263411ac30d05f6069c69e40b180ae312c6378223009218dc5ac8c4b00922cfc5708043131a009c009871f04820b3c69582d101622c2421c85610312053c3d982350e0d090659f830b06062eac33a8b548163312c2228b0903121c1c21d80b10f021cea058c989131615542ca86d9018e02c211ac5410a721c8439d85951c0d088e02b8c4b058a088c622422f8abe21ba111c0571896006c2718c8100ae312c2878c6f163618dc111830d05f6066426f89fd1575088e3298c6480af015c5a380570446006c4018a608447015c59f80b30e3e1be415f8321007a1cd438486cd1d0e24bc70b84950cee19ec33f81730a8e10b4299873b0cd617a42eb85571c32014436b86d9017221f4063821f075e1ada059c2c518b1015e12084210e3e009c009801b004a337c37e82230e0e02cc12b80cb1582181c3088d410dc6015c39d8397071e0e5439287230e42105c784422389321cd2059c6fd0e3e009c009801b004a1c1c0b9816f0166308461982230172033430386111a821b8c02b873b072e0e543928721082e1a72111c3210e3e009c009801b004a1c8c70c838b070e19b439287210bde0f4403740b38dfa0b1c012822f0f021cec02b86d70db21b8432886410e72088c31f80cd0e221c8c0598235016e084c2a8838707061c043d983eb133615842d28740884309040138013003600946678ab91ac61c7c61586fd0d361c1c3c0842102e61cec392805707161b8439187390c7d1a6e0b284931ac206644aa44218dfa0b1c38381730f021cec02b86e10e721a6c31f80cd08421c8c05983eb07051e0624a87348bff24b46324575820615d210cc6dd0bfe396a052c219014a115232bc3bd08a902c65708b3f0162395a1ccc54b073118be6a1831905b115ee0cf81b30c5d14c634f8691083a161c5dc8bc4877f1fbc2e187ea82230efc19b81108a5314a42ac44f7816e0a3c44244d584ae365a202c24d0a6207aa201c2eb0f01058e0fd82a1022e10143f984030af616bc27982390a9a0ae44f884d5023a09e471f8093014e20bc4cc80230492058c24c8684880b10146b58da4880b07ec08b82b9080a024c26ac2a10a9a08e46ce84f71d1910160fd8279022e36ac15082b90a9a08e441786e5080a13540d544058dca09e4202850903551016150854d04723bd42d785791b7610146af831481b3036432b4dbd8f6e0bbc7164d9d9b3a02226ddc9990f6e3afa305c60b0199369613c8dab13e215e46d24daf81b236ba6d2c1fb09f23bd428884d51b4a073a6dbc4f90a2136be05b86569b5700946d3c013014d05862a78161049113f627e81610a0535562c3841d1aa9367e259850909f936661d1839b0aba3ba26c6c19b1619362e0d98c5682fb1cb40be8b168e5b05f43964d77892e0e8a658c5511e09290620e8a411961359e0858122936708ac4d98d309aaf0c9c37d4d559cea351a55bc4451b762adc2654d538dde36226a7c3230836351e37787329a8736fc5ae4d3d9576137a69ccabb035230ea698c1a912a92aee2c685930f6525b61d385871b1519862cb85d909b206644b64657852a198407d861d0cad1ff620b83a71bb11b0619a865f157619d22fbc19f0ffa1b042fb87329a531594133419784be05740cb407f80fe355a208c46105d2104233ac65f0cc6199433d841503fd13c619881b30b3e13c231ece5b19fa36b2000c1b30d721b0438e80010cea18f433e86d303c216fc73d46339ba6381c1a08e6d02d205c433b85f900f20a6405b863287b303a41d683d89a4f163429147f385421fca063c529068e1a8a060c0c7018131e65c0817909bd27162cb89c493ef0c9c1928ade90af160c68a47ab9a4e2754042895a8de7061c04888568da30ba445d40838236020a11cc2390c6f18dc4ea42399a5231e411c819f13ed18de63c81990576388a2b4c337084a042c3d543f78da201c2148c1b3066618da03ec4d30b6a20b2000c325094e) (q (ReplayFast.packedGroup 6 0x54601082c51b5609fc11582348293009c009814902a108d609f87c483eb07d443c85bd10e107d62e385bf114107be44d85bf10d907a60f48db683b7125442641cd872e21320e1c02500260e4c05440af815e008416280830f8236ac115813f8a42315209dc29f038502be09d8021015e07d401384890026125c0f7413b815e125401082bb02761ee2057c0210472020c15d813b015e0474385413b858a01f2057c02100ae0b2400982c7004a1f143de85bb0b821f343e4854d0ae209ec1b085990a7a02ba041c02504f2369a03fc4010e2501f663a8c54804300842c4813b00fe142403e823503b6015a010c589027601f402b82c9058e00841388c3b08b21e4c0414021827e162409d807f0a1201f402b80210107020c0b1c163039a21e42da8874839b16ec2e088a482c7227445085b710e1020e00d8303023a020a010c6530616008400d8ef51bba3694143413f8b1204ec03f8509047201f409f8165046a015c186830b05f60b1c00d827904de133c61d848b02c6076c32981cd048e0c242b085811dea0fac3868ddd02160474122884d0b821f143b583d3122d09163bc8767100a36bc3a841db858a073c0cb87ef0fd61c3c2e0811d0fbd058e186830b058e0914150829d0b020c2209dc2390a962aec2a58239027615743d9413b80fe01f4244830d05f61384284823506160b1400d82710b02058c77a8ddd039e065c387407f861a0bec03f84d903b601fc03e830d05f6137c13c80570a82046c44a87f90eaa1df405b840480ff04fc0b2807f099e01f413d813f058a1f043fc813b135a1be203fc27d00fb01fc412813f00fe13d441482590a86015c128807d046a12f426984d10a1220b440e83db0b8214943b988190a6a0a444f88e97104215f41ff8159085a1ffc40a8449041a0fc229ac2c500360c0c3ae87d289eb01fc27a852f892a204227ac07f10490946128807f027e1ed40b284cf058a36341628bf4899f009c0098d0487e30a5435280bd0c3d0a4616484f50a6909461628235187d0776128848b0912165203fc2c5046a30fc09f81dd0522015c03f8241099e1c8c24a83f08a5b13a445285bf10e913a62e285b910f10fc642685b910a101fe14882ad00ae0c3417d807f09b209462aa81db891e211203fc13f00ae076c14882ad046a094420a85c50fde1cfc03f812284a30a4409f850903b609443f78875084e3a5a128c13f052214241f8848908fe015c15781db04a208d425e80270026006c01284e90fbe1c94434886713e2151c0ac852d085a15f422488050d420834442807f0ef202dc3a844e9852204fc28483f1091211fc11c854d00ae0abc0ed8251055a0b241638e4f09d214e43d98793071a109c1c985611d2e1f3c3a287d90fc61f843ed820d017214bc1a38547101d13a6185802501c61ca414143f180ae076c15682c90bfe34044f88e970b4a15842be83eb02b213a41f886750b861c1c1ff88090efe217c05e80d90ed50fc644e873f101a21d408c876f0f060fc43ad44e98b8a171c44e44218cea22742e38874852304fc11a84210521133e2de867f0f99108610982ad02ca0b14181827f1576153c12282470a9a28046cf81dd039a1ec2148c13f02ca08d410f829102ca1082148c2c505222aec500893b02de26ba210c01300361c12148c9ff127205bc4d6421f804e004c22e814e827f0a4409f854b097a0b14376413f827e0a4427480570592108426781d11a020aa424d8e0507d6224412a85c710da341c1ff877d10ba02f410f839110a9133e210813f09d212f402b82c9099e142429a86510f521264424465184aa16f4441888d0a4e10b472e8448899f0c3417d84dd0cfe2242210c13f0522015c2678421052212f416282c70a9a15c434d8308827f04fc3c8882509322042148c13f00ae1944148855509321652391c8a10b722272328c13f00ae175c3d284950f2913a609f823500ae0b1400d830309d21e443c487230f5a19442e287a50f3a1424727875c8e47015c11a813f09d21dc42a587228ee31e243c882c500360c0c2eb87a90b8e16f43ce87af0f4a341c284875d8112065a03ec829106201f4412467f8b8616f445284d3113513a609f805709d21f4c33f82910bfd19fe02b867f0fe21534391c239157519fe2de87e7092e1faa274c13f046a015c16287230eba13a42a5867e8ebb0b142a6867e89d30b143ae8825106208e42848481157620842748a208ebb0b143b885bd112208e42698abb0eba1f123b8c2c5113608e42698abb0f9a1d760ec8a008e4704fc11a8057058a006c18187230522065c04483db0e0e22742e385bd10ea393c452470780ae19d42e185b91c9e22821edc057105a20a42da85c11062393c40c4291861a0bec24b849109b1065e5bb8d8b187d04fe11a82c5187e0f6c09f85890e0e06a412f8235058a276415a829102ba072c0cb8d7f0fa90a461628c4d0e0e06643298b7700861c8c1488c568e470c3417d83030a12140423e84d88e0f0c3417d84df091a30ea2c4c2c507b619fa09fc2c5004e004c2c487a50472134c26787870f3e053413d878b027e1be64d78aba8ddb2aec34dc215143919fe4ec8aba8b13015c3d687a50a1216243d485b50b821ebc3ce82a10b5e16cc72785610afa0fac1ff87710f1a1e6405e80d90eb916263d287ad097a0c3417d847f09121e84270879f085a) (ReplayFast.packedGroup 6 0x15a057c52b049e096c0dd40278472009c07380cf029e091c057414f81ce009c408883704e22122067c811106e21442df8056804f039c0a88027047218f429e85370745009e0aa815101ce20dc42888450472015c2dd88490a96125c244827b004e004c0a7827d1576033a0aac08303f62112073c0e71089054600d884c81cf05543ca80e71092096402b801b109a07d441d85270ab21b7c316815102ae134c28884a109e621442de827d1021055e424879510761ee461287d7052212820a8c08303e607dc3eb890d0f71039e3ca80830472105416482c70a9612241c680e700361d3441d88350a66213412b80b90a920d1c29b863d0a4621442b085771002083414b8197102205440f987d702ae18046854151803621342a582391576006c426854b04720b2416385370a4615dc400820d0ac2122441d851109ca11fc0a84197823a020a0aac155092e21220aac083003621340fa883b032e149c00d884d00ae05940aa808303f208e412a85bd0ab2214436b86d903a218f443e86410fae14fc0ad87f50d6a092c27287b909a614420fac083047214ec02b863d10a216f40cbc11d1021020e11a81f5032e1c8411c80830a7a18f41418d1700ad065e38f8283046a0e5c0cb825304aa1d5a0cbc083032e0a1429d872a850b0a0c39a8057050a16f4245887e850b1cd411c80830c7a122c44141978472020c0cb873b050e0a1431e428780ae0a0c2de8740832f1cec29981968427084c29f852284f3152c21a42718b8e015a11ac05704e208d438c82790e4d08d60418537046a1c9a142c53f0e210a0e1388718846b09c438c80830b7e08d43a042798b8e1cea138c08304a309ec6d542478a6e18f2122c53d0c7909066a0869c83eb0e5c38f41ef87920bda0f6cc4303662dea057c0af003620b20a6c3b5029907a62a6891083bb0bac5be41c784b618fa0bdc25b0a510136026817a82ff071c0bf401b8b06006a0edc2f11b6507360ca8de682c7129c54a414d8a3e0c1a0a4c32f075d047e1618dc082370a343a540838e7e006e057801b03ea004c01280830c8a006c15d84891876009c0098497092a0534067c17d0f71020e15d801b01061f0418682fb09be05f411581488037015c0e685c1019e02bc00d88311032046c21387128237015c0e685c1015e006c40c811b02321c6208dc01b039a02bc3b987ff0aca1d8413386550e920a5410680cf015e20c402b8555023e393200dc057039a1704067830b004e004c00d802503b6046c0b185410e4a0a8408b877901c61d440f48805041a159414a8d29048a19541f58e4d1dea383427c886902b61f7a08dc0570b82076c18580250236047407187010e821bf40ee81e90e29077605b82a10e6a08342b2829504ce036432a83eb1c9a3bd470684f90e5e056c38741db8ece047437f41cd815e20a40e681db04f21f1439d876b06160bec08e887107ca0f4c115891683b702bc414805703b607742a041e98542196a0e6c757019e22840e680b701721dfc203885e839b10143fd40cf815e015c2cd80cf02c607342da882903bb047439d41db83f61cea0e6c59b00ae033c057882d02c6047439f41978376365a067c057019e07a444a85b710d9033e24a884d092a015c2db80cf01cf20dc1c98832819f0d4c10240af80ae0ab4067859b0b7202bc0e68250819f039c4528057032e0ab444e825503ba220429381db019e07b20edc0e7114a015c0cb8421055a227412a81dd110216541c588630a4e150c72782a50f062034147820d017a176c02b855503b612642eb41ed8aaa139427c84f30bfe16940ad86b483b715540ac81570b4a0a442ff419781ce015c0ed81cd032d076e07381da83bb015c15681dc838711ec244850082a3265c41f40e781ce054402b85c50386015c0cb8495106d07a61cb88448387039c0a883970ec5055641f84810f29054602b85c30ed5047e08f84f309f216940ad85fe823f055402b8555059211e42d2815b02b217fc2eb82a903d9039e02b85c50b860ab4009802502a215542108251014e1d5c05480e704a62024106828b03861dfc1558707070a100470684f910be1694449811e838702dc694860b0ca9054602b82c900260b1c0128d8301520e4c1ca83890a5a065c3a8868510b21e4c23f82530f3a152405c880510d20564066820d0516209a08fc5ff01720a4a057c52d106220b42db881880ff07bc41240219b5601fc057802100ae0b1408f827f048e08ac09f81c30f6a16fc3de411f823e015c0a881e900fe076c120411f80ae05440f4811f09d107a60a880af00ae20c441685b7023e20620a8c07f015e07a40a881f58a5e20920f4c07f0042004c29b85710c7a35342cc415180fe015c08f8197092a05444264197912a171443641518b8a20da08fc1c300fd02260fa869280ff02bc03f805702a220b401082c518aa161c18582fb09c60f9c057815100fe20b402b88290b8220641c8859480ff015c0a8842104a201fc394808902a202bc141408980ae05442108251015e155401080e7050a08ac1388e4f03d2155413882c500360c0c1df8089032e07dc08f42718a1a06aa073c2c9058e08b43c9407f86160094073807f01c5094639185c30b7a22920a8c1511b5600840578057058a09fc1158247027e16f43da4247842614fc31e82c504fe08ac09f87cc846b15342b882390f65))))) (q (q (q (ReplayFast.packedGroup 6 0x24c1d4807501260c8425a8499154229fc0d08e010fda17d462584391a751266190819f093238042f68d470bf210544258db889332a0c3f68499151112d652c8a4d14a206743f68a61093310e452044938426312a1d4c32109320ea42488493181626ac4d48bbd08ff155c70a43a980ce13941d4847f15f10ea602184e506420b0c3668ea91c0e24bc33c867d0cee2b8c580895712a606c40d780690d2e17e425484ab1ca636e423880f30d661abc32786f507522c2224cc09d13420bf407180f11b7217e433b863a892706841a48e0088ff11fc5914491833e1b6a1a4c6fb0bde0d221d7c3af1761122e1d384170fba3a02240c063151911fe12882a3189511f62fc866b086911e623a84b9086d118e0048135026e20f222cc9cb172111362fc866b1236277c0d7843108e21ab432443a98562169c1d4444992922afc6b48a6c886b36e448d89df1cae0a640ad80bd01f6145c30d4433883631da216c0631525108e33b81438bf236e40788142884300f419086cd1d0e385c38486770cf605cc299866b0bd238645798050880f3a1c0b78196880b107462c4401972229bc68f8b70832b35fc0ca8ec0875310741d443ff94ce03ac54d43f1987e03ac5ba41f786420d0433b866b1c3224bc33d85e91cce3a1c05c817303ed0f9e7088e80877f0cd41df43e5877a0a4a1edc063152d0d2620a884e816300f419083411c0e1c2470b80b10cee0d245b643d3964e086456e414d866e05321e4c1a91bf50efe1de84bb05250ed61ab8ede875f03ac66043a98b0e172a1cec467162d0d965ab836514bd0e6618b836305d21f1c16b845f001e00344a587d085570ce418d84b30a120aac71a8398858b12cc28482c48733113416243659b362cca0a6c42307661afc18d829306360d940a64315862a2aaa0abc1571d0d08d610c84a70642396c33e86c709d613fc7578234872336c4646438d8642385c3668513069219da1b2c59106c905360a68d7a870b161c09e84c280032c047758b2d12ea227c421800086c30dfc4cc431597320234645431396e2267460b42df8a8e152416f430d866a38dc35f430b801e3712183c2ef1332053a171c67b0bd200f46b981fd8cf219dc2f0866b05a207f41714303866a0a7416442fb88ea12d2170cc31181608645b742c9866a38d46928292858f1b44596406980d237220a7c4b3066a3b946e185010b5216ac23a83090a4615740a742c58b2e1362109c41d1d79047e253804300ce0c841618e5b050a381c3fe86790cee06dc08f85f90cd60ea46dc821305c104c607881ad142d02fe1758045005e0ce40358c1306d61fb43648d9305fe060c246847d092238d4321839f049204c40604013802602fa060c01301810aae00984328553004c65742a18026269a14fc0130ed90a760098572852f004c701429380260c52014c01300510a462538065034238043bd85ed0bde2914540428f9a5e1aec6f0420b8b2e082c0cc892c8417082c146c6790d990a2e0d48e72840317841684187863628ba096c187011a0694287845d1a0608040968d12850f12cc19086cd0e1219dc21c8d491af10a1644c8e5a82730c8416186cd0e1219e409c8008850706cc703402781ea009a138cbbb1b3d096e174883884b30a8c2c38e87125e19e40b2846b0d3e208c32e4251807a0b0c33b80cf0cee091433585471b59093e2a786d484971b042318100848f0fcc70c424180ce0c8416186790cee17e4335891b1b7236b470c8e87036a139c0db80bd02e20bdc282824083b7019c19082c30cf219dc33d85e10bf219ac2f4891b1b5a076c2738646848b019c01e8321058619e433b867b0bf219ac2f4891b1b7236b470c805302b60a6405e81710c0a193c30d86b308e210c417b8e25075a03ea120c605075a299211ac03d0642344472d421f807a17e43358e49097e36b2058c92f02b63a1c73682570161084e05e80fb0c361a241bb421186421c2470b86cd125e3a1c21685330cf605642f4862904ae399a107c1490c9908361cd8495073908163848ecf1c2d07ee0d086da83f30c841618e5b094e1b120fbcd4b0e1107d60dd819283e705c418941d1867e06ee20e8c4a832f0c843668e870e12385c49786770cf614cc216866b0bd2112c70c8e670d4e02e412b84fa82af0c8436687091c2e24bc33b867b0a6610b40ac866b0bd2112c67e89331cce1a8405c824082ab161c20e878f0685054601c83270c65039e22e8d30819f083c10885ce815f03d419880e91a1d02b61a98e7e815309fc05540898bbe2fd2041c635037101fe12984f70bb9000625380010989015e19086651c8d00862a883988027004c0104027882e2db2012c32103fe373c171401b86421a0419f4013803608140128013113a0e540134013804a0814013801309321eb43ad848b110213543708739070e071c43140138aa6004c0678025804e004c056802504a2048a012c0570106045c03f84950111004e012802700260e4405440ad804e0bbc05780ad01d6024c04140ad8a9a15c40738013004a07543d58245015902be0aa8027015e126418682fb092613740cc84bd06a6091471c821512e502be013815505de009c25e8245042a15342b880e7043e05443d58943072a05bc3c58743015e1ea20aac0250a9a15c407380130159054610a89b4829f1edc25140e785920b1c10940cf8a82) (ReplayFast.packedGroup 6 0x2c642538d230bf617e434f8677098e07bc73d402f817e01a401782c902622e1c4ea82ab07e104c65bb842902620bbc65889d9032904c614e89ad01a60aac09842c9817e30fc0178069017e0b241908f03172e2da46c485ef0cf237f45cd42c9987e2fd414ecd63151905566d48d9c8263305c6b18aaa817f36c4034802f02aa085405f829d05d228445c6813119410a7610a82e905920b4c25985090c2a0c6422d84cd06d20b64006801105f60c0c5c78a1506720a7442342d3864205f40ddc1bb0df50b261748417074e07742598509131e0b540cc8da30d290776019836b1d021ba433c89b117a502fe017806903ba0c840aa80bf1b1217bc33c8d9b0b1e2ec46fe8bb6817f366c10a80bf16e10776017806902aa0c8416981dd0592358c6c485ef0cf208541748343083a2b2c18c845b096a003416c42c9842a0ba4180841d16e630e461e89d100d62d746a1862f0966142430a8319077a00441b482fb05910c0619083431d7a19e407485ef00e206644c78c3505af37a45e141dd805e01a40aa81dd05a7085417482d31ac62af44a4813114d90b4e1748c2f137e2dbc098c4b30a12185418c845b099a01ac19c813083bb0b4c0ee8d8885a7105c1908e811d7a19e407485ef00e206644c782c78eea2f0a0fdc7bf15090556069815483bb17bc7074155864205540fd8c0a82ab074470081a10bde19e40aa8c4a83a30c84019836b0dd2312c5de814381d2084a069c321092101a6017806915aa2bec4b38b1d12d20654069406980d22c2a098c29d05b2211c00882fa8113366c2c78adc80d32bdc7548a4f0b1e2b42017c069005e177c61f8131005e01a40448d89028617b2098c02f026201a20e1c31b0852165c1ad84d88263177c586406980d200ba069cea914a501a603a8093042d00be0e18069058e31446cd80d31942302c0d08e010bda0c844ea8131193e355c20a802e8263312c20d8d5681a7366c6398bfb1b1217b419089ed1a8e10540ee802f8bf236e407885cd066a010c68d81ad005e249c09881d10b5616a41ae80d3108e219475082d683bb077463841d185da07420eecd9b113e10cc6ab41d19cfe28c40ee41c3838601a416382d306023014644833514022754021832103a2322c2598509063e17b42fc866b1a3636e40d680f10a0211ac1738371060d0c7e70a8de91799074619081d08603366c19083011896107437787751c2a2f4a180c3210602074670085ef0cf20742180c321189610742c383430cf219dc34885f91826278c6dc82fd177a03c43fb42d3838601a41638c3f05a6366c62442d3882e0b4c0d08d5685a70dac6258eb90b0e2ef410ec0e90915070e163806905a6070c5fa837718b1070e18f8215005e366c19081c3035a246c2fd85ef1b12272461a892718261fb4180844f0439070e6cd81c318fe0dde0cd8373883a355a0e1c215005e366c4e48c35124e109c0e1431f85da0c840cf80ad1a8e1054658802f180636242f685f91b7203c463e89fb066a249c09885ab0b52034c24c8ea1089e0b5e23a84370f6e006420141dd85da00bc73f82d7074611ec5f541c398261fb40ee82f903850b4e03482c705a63a0433c85ef1b122fd2169c31f1b36010c74086790cee17bc2fc8d891aa20b4c5e1431f882e0c846a342d386d63ae2034cb0b00d22c4a10ec33505da00bc02184271492126417e85a9081e10240788107021a07341b88dbd1b72157c2fe83a30cde0b4c18f82e680d30b1c034821c83d3102c1d0855d03d1087658681479b362c5a098c0430bf219ac68d81311b7102b620e83430cf2290429884390159034e17e83bb10ca1f2a034c321068219dc2fc8db90cd6395c05e89df0a8e03c433e87530cf2010c70381b1035e0b1c27282c315ee06740698415082e10d403484a908e21ac4359868d06ee1464327816d0dce078a069c321068219e4348867d0d2e19dc2fc8db90cd6395c57b819d017a277c2a386210d3e010c70381b1035e08744b282ef166a14c45208bc50692034c1a3843d09561a1c0a3868e843b067419083410cee17e46dc866b1cae02f44ef86790d22010c70381af09ca0b0c176821d086a0eb403484a908e21ac4346869d0a620f5c5aa8583084e0dac1e7421d85da0c841a086770bf236e43358e57017a277c2a3867d0d2e19e431086910086381c0d881af00ce13941f38373095212ac23886ab0d66051c1a48988828f0674351864f043a110c0b681468693161c1b8896d07f20d4c2e48553073d0b1e1d482c706922a6c3df8aa285ab0c6422d84cd138e0b521a4c2c707d20d2225ac50909660c6422d84cd05aa0b6429e801105f60c0c10443e99c7a19e42f78d8914f90d2616383a914ba294c284807501261b42163c2c7075201d404984e506420fa40eb8ca1190e263c0cc834887d30c840eb81d10086019c19082c30cf219dc33d82510bde17e406785e913560fa2226c04300ce0c8416186cd125e1b6c33b867b04a2151c2fc80cf10a5075e1908e870d9a1b6c33b81d71c5d0b1e1d48075012612d45a58509058d03ce021806706420b0c531816f04a2179c2f28cdb1d0217e4335847d1a3639e470c80f300d206bc218844d08e2145477b86b0896b019c27286cd04a22c1457d85090da112664238d98875301d404983a9151a0c8424c88b506930d24038449995f63aa458e43a980ea)) (q (ReplayFast.packedGroup 6 0x33bc70a82c6827f26fc3338c2e81e70b0c6d88b83007a01941908bfb082e3a041f3893f0cf219dc254866b125e3a1c70c815904ae03ca09ac02f17e902560d38e1c805f000409a8095005e0c840aa892d0342051c09f8340828f066447a814718e5055609a800102aa06640d088f500c60f6c49b866682ab0254000802f085a00040318373153104d604a802f064204d4628813f080a0cfa09fc04300ca0c84161867704a219ac0678717048104d624080008257023c15d848717910256095813f007a019419082c30d9a1b6c7438677026a02542e7414793de199a09fc001005e04ac3df806311ea3b440f28147027d02ee28680ba828f23d40f28063028e055449b8d6882ab2b2470085ef0cf23a04562414785222a5a09fcabd089238042f78679041239ea095c02f000204ac240892d0332143c5bb808f027b0aec7708206825704fc0ea863700e217bc33c812b173233040f28e81198504ae0ea8637103e315c5bb89dd1ad100be01780010a1e24b40cc831b08522712017c001005e075431b802681af17e40c040bb838a093c6b4402f864204fc36d402788521f1c1b182e908be113c010880710f50006000802f01762be406b8ad3027a2c8c19086cd1c2e04ac33b835314a219ac1778e571d720dc4573839b004e109c592413d827a2b4a00fc4b3052e007c125413d88461b3209cc429133d035e000802f01762be406b8b231e062944095c32112c6258436685131c2e3a1c33e86770cf610fc223835502e205a434b866b0bd2386473380b9019a181c3088c4b0d962214371841d0b3a16142ac85c881af2be406b83211c2e0d4c214823c81af3bac59340bb805e000405d89ab1352035c25e812b16ce082c6058bf3177a37a46068c4b1756106c167819306a63ae453f412b81ae12f401780bb135226ac000820b18163c0c0fa8a7e81af02ec000802f181e03ac5b389711da902ee000802f017624b4289813d1d0e2a2a05dc0010256037c0a3821b1daa010c03283210586144c3668e17027210fc2238677069617e4335891b1b72277c0ad80bb0532035c2a386030ba21acc28d86190d6a052407d4147805e3c0c5ba412b8002175401782cb08b205f476a402f825600bc57b412b805e04ac00081571c161da452741438852230a095c0010a26051c0cc812b02861b3433b866b0bf219f434b83211c2e111c21f8157005e0b0c7818ad100ce010c1c6891b1b72277c72b80cf035e07642a3834708e21aac35886a30d1a05545a68b5b0b0a238c2e541558a120a1a0a3c0010d9a19dc33585f90cfa1d4c289843f02ae00bc161816b025600bc366867d0ea62b440458155028d04ae0a180010d9a19dc33585f90642385c1a98513087e055c705802f0596244c095891b1b72277c72b81af08e202f475c86b115e21a34013869c82870004289843902ae00bc0a1819902fa0c6c69a8b188287000436686770cd617e433e87530a2610fc0ab802f0586050c0b5c0670086246c6dc89df1cae033c0d781b10a8e11c405e86b30c9e05b40f182b11635050e0008157005e0c8470b83530286144c21c8e0b02560c6c1628ade82af00bc10c8ea9149e3c0c568415585de018445d88af02ca125c26981e3117a170c45f41479e062b820a1c08b08520bbc0308d77117504ae0758adc805f0e3c095802f06420004248876914f904c615a8154825700bc000838f02620c84248812a82630c840008491005e04c41c7806505861b3c28986cd1c2e19f434b81430a6608540ab814707aa0f346ec842f08961a8434c84b10db2159c2e485cb04aa15620a3cc31137e051a0abc353082a0f4413c8c31028f06545b741439c2e14cc0278c3307a20f541e68dd9085e112c35086a709620884308856d044a032c17788d311a209d446a413180020e3c105832109222ffa095c3210d9a19dc2fc866b1236277c0d78204805f0c84000849100ca08641a086db0d9e144c70b867b0332066c2f4802f0256037c0a381430a660c84161819706aa0f441e689310261050e33b866b0642385c289853300ca0b0c54189bd0285051e1908e1706a6144c21c84c0828724bc499815708da083a095c0eb080100be19080010db6066c1a0867d0d2e385c0cc85130d9e0864248806505960c4c06f802f025504c62568dd8825714cc000832105860bbc095835507a20f541e68dd9095a15142a185c9139d04ae27282e11866360404588c1185900be10c832109220b2c36d819b0626385c1a98513087206642604001800200bc58540bf9c4a383a017c0bf000200bc0958c110262328c0a18aa50f7e32a46258511034209620a1cca306420dac75c8c4b02862f52098c001005e0e44095c0bf000204ac09881d1181504c6000812b017e00bc40f87bf05d232840ee8ca5084e312c28883b8825736c405fcc3f000300041c78bf5000200bc60080d31b6202fc2c781fb06420b0c01e83411d0e24bc33c86770cf605ac0b9846d0cd617a4732805101e702e403280cd0c0e04ac0048095812a1dda05fc0bf03f6366c5b88c2f0dba17e433b8de1187902fe0eb87bf16e100065868db1161a000457b8ea900d3163c527400195ee00bc0008069169a2d2c56c86dd1b3617f41a88a5880d32bdc017814700d23aa4525406980860a0c0798364800312f40348b4d00022b62034cad10642067416180670086) (q (ReplayFast.packedGroup 6 0x24401e80cd097a03ec56a840715a50246000812b149e0244096412b95a2010c07dc283161503b610c8a50819b119c00040b5896e0f92029c053097a02d405ec0010266065a05ac00108ce2c32029ca4f1d860002028c33508260c3c2834027862236e200fc3210bf619b433c8ba88037105c37d401580920c52004cd89187d0006000802715ed000609580270002006c028801f01f6002400a80670a1e00f41618427016a02f43608135059e0b442f28677088e399c02981ff02e204dc20e80ec816b03ec004801507d62d3c1c68758803f006c00080270256014407d831b001200542878b1b003e2c6200ac0cd03aa18dc0f28ae112a2005456f400987d604f401e85130eca014c09b8e67088e019c19082c31cb6385c757892f0cf219dc2a380090cd6076c05a81771c3104f607d813d019b0fac0ea863703ca2b640668758827b0c841d984251c2e0d4c15340fb87d603ec7758b4b0eb210745ac40fb8f4e00f416183c5084a04f40338eeb16ae14343608135059e0b442f285331cce03ec029413d83aa18dc0f28eeb15b9003622d831905d20b64008800d0c2a0da425982fb0606133205ec321130a261c5ad813d1699005642082a10c1a33ec00a405180a2050c05e413d848a37f209ac33515e9014605e801b0256019c1f5803d06420b0c3b2805100a605c40b486cd125e19e433b85470bf219ac067891b1b7238640db84e7016e0bdc1a68d94817b006c0008027017a04d409e81d50c6e079421382e915b22b7c28683b915c104f60ab8ad4826b075431b81e512a22b541cc8ade817b006c0958001004e04d405e81d50c6e07943df8ad4819b107457040bd83aa18dc0f28add1cb63a1c33c869f0279006e013812b003602f458a8067007a0c841618bab05a205442fc866b019e033448d8db91cf238640ff80f901ee151c0ad83f50cf219ec17b85e909ce014c35a81711a8905465d582d1059e14cc033803d0586179433b8e6700a63a0407dc171026e03b614680ed001102f600d80670256009c19080bd01f62d240a88251067e10745aa415192f625e41208de116a903ee0958001004a03ea05ec0bd0036050e095800101f70754033803d058624bc36685470cee033c0a840db85d20e8a066c5f90cd6091c6dc40bd8036009c00080bd162a01d4272833b0636143c2728de508522cd420d859f10d624842d68b81076e0a4a05ec01b00ce04ac01e802706420b0c0668b5112f225ec1a28e5b1c0e374c33c8677036e06d40b885f90cd636e470c80bd046e187407d80db08c5033600d812b004b019c19082c3125e1b3433b85f90cd6246c6dc8e1909ce0fcc1fa8dd8803704ac01e802700020c840a1815502ca006c0b581811d02105c33c86770cf6009449f85e10cd617a41688e1900a61adc1ba81f28037033458a850f011e0c8458d841b1cb6006c17183971185033627f803d06422d445a5897f13023a0420b83a70cf219dc33d8025127e178433586730bd211b423782cf1c32014c1ab835506ea05c40668b590c0e167c44286cb07fa12bc2c282950add059601e8321129a253c56d8ad91d02105c33c86770cf6009449f85e10cd617a42358d2b05a238640298add08720dd40b2817102d2143c24e80cd03fa0e5c570860710fa221435a82890b4213942d9892082ab05cc0aa417d930635a20b9c0f3000105560a1812b00020754013863712a2055456f850d1dd62b7425981c282ab2b6c21484e509fe2b742878ae10836167c00d8921122a0e542478179128d050e09580270002050c568815502e62cba0aac15502f906060ea863712ee35a45a6417d82ae05ce047850f0da1055e0ea863702e50556047850f0da2139459a859f11923a1c74b8ef51965050e0138b17025600040ea80270c6e05540a1815715a2023c45d82e902e725a46b48b3282d7075431b818082af0c8428686cd16662d345a98b5b0cf219dc20b8587074e1a4433583d71c320d4c1748371073e12243f6414382aa04ac00081d5004e18dc0ab816b02e605f40a1818192fa35a45a941438836050a0bec1d50c6e2d6c4c68d6882e70004013812b02aa055c3688ad482d70004013808f15a1055e190850d0d9a2ccc33b866b1c3210a41b18371041905560958027000204d41908e5b0cee19ac70c86790d3e3a1c09e808f02aa2d240ab8b5482ab129c72d867705863b4c33c869f02aa055c5968aed05d203fc38d88ab07ea0d120abc3851a5d055659a8b4f05d21c6c1f3413d95c22b641c2828e826b0004013812b1cb60c8433b866b1c320dc40798ad50852096a095c001004e00be0318a4e804f00bc7378001004e012403880f30332023c095850f027904ae042812b1c2a31ca017c001004e01241f18135005e2a4c70a8a75028f023c09fc0ff125100be0ea87ab0bde19e401781fe826b0004013804901e7023c10b402f83ca0822013c02f026a03cc00081d50c6e051c5c1802702ae0c8400081d502d63b540cc813f02aa38543df82d682d7010c03282c30bda17bc33580cf1cf2151c03d41559386199c61a41478002075431b8155004e055c0a381991da9055e5fd811f089905566d8815500c607ea0aac063150600cc1b586e9151229cc2c3821c81e704d400081d50c6e00bc0798b6503ca2ff2079c1d50c6e36c4496819901e6051e032813f1d020f9c33c84a50bde) (ReplayFast.packedGroup 6 0x6e190801f00860194161821b17e602c400d866b019e0b7c05e81f91a1200bc23e40b3816600540528a8d003e02e410d401b8cbe19dc16783d103fd005600a8c51003e0054000805f01d2006c5638b5e8037007c00d805f0642005405f808f01d20cfc74084150576376c09280ff17b502fe00f86790cf617bc2f48071033202fc061c10f000102fe00a8087814a2a3200ac01b03aa18dc00f8085002a021c0248a47017e35a472d8cf6817f007c00086790bde178403882d1006206240cc843904d1021e00d801f0092021c00040158036007c04280bd003602e400f808503aa18dc052806f0bde19e474080bf002a079456140bf803e0194161832100de17b475885ef0cf207fc1e38647083a3a0433582df07ba0d5429980a50002037c0d280c714e2030c05f40c7800204cc25640bf83ca2b1203ec49107fd014e0758a6e8037007c000801b00a602fc03e80d3004d01f600f801b00a602fc190807c817f034c643407d81a6124a029c01b097a007c19080eb09222e3405c805e8037017c05f8c51014a007c000832101d2031c0718053198601f400d40e380020c840d4810f0bd219ec19f841d158e2f7a063cac714ed02fe02f800101720ebc0d48df304d902e600f80a500020c8407480b1033209b433485eb021e2b1c53a40b3814a2a4a058ce3907a21bea013c0e9004d02960008099831e0bbc1858091845638c2046c42900ae0ad4091405f8d9e007a02bc18f005a0bbc71682b9044e098a029c0e91bd22f72028c18f08ba00b40d487e500bd013622e83c8805f2eac1684027958e2f32012c1a90131007e013802f0852007c0128b15066a0ecc02b402f804e007c017804d00a2075431b8001004a2c4c4af8b15066a109c58d841d0546161c02b87590cf20bf41d283bd07762c34348887305b9007e00f802f007a009c36686770bf236e46a880f10f462b9200fc01f004f014c568401f805e00f4026802500a2075427283210586019c00f8691004e0bdc589895d12b212a425584171d022c6c33e867712da161c34b85f90cd6381c4978db91cae056c07c83f903721724063863080a701440ea863700020094047880b12be068c6e34027804e395433b85f90cd636e41fa8e56804f0fbc1f68026805f00bc028404d80a60134000813300a20754108404d80a201340318a5c809b00940008051011a0132029c00100a603b4028802500020236259818680a7014c0468b1700a2009400083211a6e12cc28581a5165a02445978b35066a10746bc8dd4812325a4259804300023a0433b85f9043e35e46dc8d51060a24f46a480f115d215c405280e2811b01440128001012234dc4b4808c81232cc43798a5c811b34dc08d8a5280a70004012805100a606940618ad080a701440ea8637004a05f456e4051961600942728053011a02cc02880530d9a19dc3358e5706e2293c1b38138811b2c34048805080b7105c2154051819a014c028802509ca0004099805b12c2258c0588b1c80b70334028802509ca07dc58640519626014c026802500021144021895b149e1b341778e070cf219f433b81ad0d221a5c2fc866b1b72395c4ef8b1b01e20dc4235841d06922c5419a842703d20142026c05b009a2c5a02dcb13011a0ba40008461006a0c84527818f00be1f9402d8b1a811b0e74000404d86420d0433c85e100020134586405395a2014c25e80eb019a2c32029c0530002205c0008133032e2c32034ce5901cd014e0298ad080b706640564053804a000402d84bd00d2014a044c4270b52348202dc0250672000410a805b00a612cc2848e350316293a02dc46701122972029c0eb12ce25a40c58a52809b08ac71880ab00460d4c76d8d30804b2c64029805b03aa18dc0268025011a0c842538e5b0cfa1b1c275867b0bd219dc33c85e103aa0004345842900c6293c05c8235161902e633583211c320dc4497846f08da000409982c3129a2b541678e670e123a1c1a98533068e095c05c820d02ea189c6a086cb110a1a742b085a3051205242d78896811b00043458b3103aa04cc031821114b90096029805b03aa18dc0268b17094e018c0668e5b011a19e433b85e1004a02fc0728ad9046a2cb2072c2c3023e0a146f48acc804b0004161802510ee2b5456682cf06a60512066c817000102fe56d811f1691023652c811f149501360798b17064200040c4804d011e02340ea813305860794527892f08de2c5458984a7017e1c6c3988703161a1c2424a8441067a1cda026c4a7011e396c33c800108c200d4046818905860ba420881e505b21c6c47282f9019a24bc235804d09420e4c2af8d3f0e7a049a066ca591c4a296a02dc05300b603941e98091019a00040c7802d05de0c2c66f40cd819a03ec5698235163903ee1e280cd007a0a0c2108ad481db1a2c59840e580b60f4c0728b23023e2b4a072ce5b0cee17e436e8ad0819b03b4525405b81d62c3402d80918d16000202dc0eb161a000402d8e5b0cee19ac1908001149e38641b88461006a033419b810b012103360008a4f007a396c33d85e9019a35cc3f440cd962e0b0c0008a4f125e11ac5898461006a0ba420882d905fa0bfc09784a7050a03344be8aef108e03fc13580e4819b182405f405b85da016a048c2e9084e2a1c16c40539632000402984bd0266033404880fb03aa084458640fb80a6)))) (q (q (ReplayFast.packedGroup 6 0x38c002845d08a212f400d80cd0a1206a401283390156021c06b84b31c6a05fc6e181c908ba011c0c681530e7a012c051c37d0181011e0d480b114261f940b0873d017d00960238025000a006c25e80cd0a1212cc19a8e350276114422e81a9051602ac13d814b1c26054c1c080a3090502f619b80c8801f003c05e401588ba0052044c3bd011102e619080b881cf152468c40e5897a1cb206ac54702c5013612984f6808f009402680050a12117404384b3035216346a488a3008d021e0028509051501360128005078209ec11f402f817233241988b9c804b001401480248027004c08a40258a1200140d4845108ba12f400d80cd1a9202ac7728509000a06a422e801b0966009406a8093009a00bc04380e38e260ca2017cccf146e28cc66b8ba7156200bc66e404d8a120014145845d0352352406b84850099035e28484b304e10136026800481ab074c00240cd842a288a064c10b1431030605180c8817f0df406440bd869e03041c140478276011a055c4b31c6a136c2c98d26814b0eec32b40a184be02c2043c8b9118a16f4464406d89fa0d6202ac36d0155011e27e81cb0a0500ee490891f0b7a242201cc06d00710016023801b161e001400d80871bca3132017c327082e0cfc734867701ae374a002c00500362fda006c45308d10016002801b18b90016066800d005e029407180bf01421074625816f1b12066c6be80551ada17d42238005007618940a0824d03d5028600d80cd001a029405f80bd0142397c6c440a18a12006c6498339096638d425e82151bd22f3c1ec8353014102fe00680cd014a006c07280bf083a1efc65a40bf805e038c19c806b003602fc6c485f31a5a066c0b7850909661bec6b682f1000a188c21c8c4d099a160c1eb835308d102fe28484b31906324c18c80d5055202fa072c0cd001a029400d80bd882e0c8c05e86fa81c7006c54740a5897a0854259850b014903566ba84cd074a215a006c02f0036003406a8d890be217a40718aaf14c62e7a071cd890bde19e42f885e9005e006c0718a6305462e9a071ca6906ee2ac206acad714aa05bc6e9400d805e006c58780d501c603946488cd1001a0124656400d8a1612f410a800c81cb00bc00d8b0f01aa039406f8049153a2e245028bcf1cd63852072c02f00362c3c06a80e3097a08540728c831926142400640e5897a085428580e5172a00345d040e581ca07c470a40e58a1612f410a8bd7001a2f8a071c01b01c603940248c9081cb0c8c20b80e5067e012437d867b14862e22071c01b0966038c64889911959038e00d80e281cb29e44918a6881c7105c1918e810df619e40cc85ef1c2a263c5eb40d58036038c06a80491bd2324a06ac0df01aa006c0248a9d17123244502803881c7006c3df8c4c80db03d420b8dd680730b0401c8067082e3a046eb86790cf603dc07c85e10bd20b3c1688e3306aa05c40b481371ba100be036802e81a7177c59b40038006343a066c01b161d031e2ef8c5c816702f4587402f84e600bc023c01b18b500be00d8bf70036018c58784bd042a1424177802f173e28b46488cd7033636242fa85ed1aae1d4c2fc841508363344059814f035a39046c281e0805f142425e8215008e2e244ca8ba71b1210742f78679068602e4017842716c203a44744047864e011c0cd8c4b018e10745e780e91d79011e193850905de12f410a80710bda17e40dd83771472011c5f380e90c1e337421380b3029e06b47208d1b01e200dc0918aa71b25011e51c8046818f281c023c4bd042a011a061c19b1aad02fe0748bce817b066c62040b986460c9c5d040b3820e0d82058c1a91d6d014607e87b6805f0bbc017402985de014200dc01b005102be03a80488037006c0d3898f0002313c259801b0a16075431b8049014b0ce471a8d688143044c19a810b084e02ac09182290261006e00d8028808f0bbc04e802b005e1ba41b6835f0786364407085230b6238b423a87b71b3e0c14050401b814a011c00d80010bbe313a052c047010e006a023c001008e310a043c31b0966142433040839d6233e41ee83b516c5011e023800100f701a45fc4053835224aa023c001003f358c548401b8002310c00d801f003200040738bf8803f01ec00dc05300da36242f685f902660bbc0158509096600045bd89e913ca010c48d8db9035a03c400d8017008e053c63480af0ab62f1a00dc9e513d22dec0158ebf0306020c63480af178e1fdc00f830502be006a041cee5084e0cd41778183003611d424283a307420db41bf85230f6e0ef403ec10d0d8501ee00086e517f101b6015806b008a0a7c28484b3067238d40ca405f8002310a017c2a9084e040c01740538002319a017c3350a120bf420786c308163a842d4837b0f6e0c2424f84a308ee3c32014c0011621009e0cd8bf8803f01b404e80288037280c2804001819a000200ac1a91a6900061908e4506423824000801f00e206640614001810e005400f80750092010c052801b003e000409983210d9a385c28986770a6617e4335891b1b72277c14c815b19fa1ad4248808280370a0c5454015803e02941908015032201f40294015803e082c00d801501663144013801f00ea01240008133141e283476a807b1a120802013c1d7003d006e05980010036068c3b2810e80370054059805f0036007c00081d7004d) (q (ReplayFast.packedGroup 6 0x198c2fa871d000235544ce802d173e2e844c98995156e2dac046810d00ad00b6177819f000601c42f685f9000200546aa83271aae1054658804f005a1b940c7803700f203c462e808d01a610e4764404f833e000c00a80710be2198c2fa871d0002355462e8ab717ed01360008b368007310c0018c4f133a2dea001cc6b009a109c1f5804f00060f1477980a90102233c480841f0195000e588804d002a319c2c3819f1bd201c43c785f50bda1d4c2fc805901e2000c6dc8be080b326e421385cd02460ab415c82b503c620bc31c4051839a0182026c059013e339c02c809f1682331c51d8a3d009e01440cf87331aba229c2fa85ed035e032c3a985f90c0e36e40268cff04ae078a04fc02b013d014602c80151682331c6728733008617b42fc8d5100a22fa202ccc6b00b20f1400a804f0b0e015445388c70196166430385710aee03444648265116d029e1e1859880b302641778015078a01444dc80550056013c0618059010203dc2cc851d0ac215c42bb80f9014e026c185818301e606ac14040f984fe09ec467890511f623f406585bf0c0e2404068811904ce23c207bc0810b0e06ac48140c39196032c30380d1078a030c040858711b623ac13e82770b32238446f85611a15030e5a18bed19da030c6134059820a2d0a028c9b900aa00ac1e18eb9013a01642cc80e11c3616c407b81850a960e4c1ca8e2d00a2048a07bc11704de3a8a01fca2b007d03ce15c82b50491000e074800308c900fe01f8cd481df308c0748bc080ab08b402a40ed9936038e0008c9481af000462040d38bc601c2066c7530d8e17e401f40c980022b5a054c68306ce02a2061c0f51b1217b42fc8db9199503060008c5c815731bc051c00118c1025600080d2812306ac47f400f8046003a040c19d033e2bfa03dc389093500fe0cf84a703660ccc2fb857b1a461b4c36e89f303be13b40ac8e7d007e0a6c6a2404b80022c7a01cc001161d007e0008c828013002463480090002317a004c273001202045884009809600e40408009014601ec62d80ff013a3594048830517f21e6c00f407b98ce037c197859f000a10645e389e718b603a4476807b1522358c1ec83dd00ee0dba01cc0090c6e0204621808f012a07040de81a7134a27a439e80390491028e62780818142012c20d8005010205e419780010e1210e426d81990df62c3a040c0a10096106c2cf832f0102385a050c001189902064908919072e0e2c46b8925123a05ec6ad81c680f7022c2d98e9702120202025c04100b500e669f804b127a35242c680a3061100260048c6900122dec00480a1007202ac03d8b11017f06cc197859f01be066c6c48eab1aba17d42f6816d02ce1d4c36385f903c213c427789f3055e151c218847301ee3512055c009189d00e601c800918850286004805b800a31b2020c005004b00046314009804a2c5401c8069001200940028c7b188e2dfc192800503662ff40cd8d891aa617d43a981e10b8a165c0e78906804b00240348039000a106c191805b01560284012841b0646354c1e281b300020d0c33e86770d8e17e4278885b1a46361c218804108e61aac30b80ef039e2372050c005007201a4004805b06360284569859f0646106c1a186770ce619645738429124205e426b40a1800a00e4034800900b6167c20d8b7506360282055c005007201a4004805b015602fc0008afc817f2d94191841b068619f436386790bde06cc038885b033212942ec40ab80b6167c20d831b15f22d9c050c0a11aad016e191841b180202ac05f400980d200e4002800900b60c945fe80c1171e2b6c5d7841d1aa503066238b1506ee31c202dcca7186e2d4c67a83771769002620d8323007203040048b75004b354c56840098182002401c8069004a167c191841b019206cc0618001068619e433e86770d2217843a986c70bf219cc278885b13e6348c2a3843105ea03e407b804107f611cc35886b30d1a2c4c000825d06f2016c16685190b0610e432784db0332077a064c03900d200942cf841b000a2c2c6ab81991bc624844648119023a024c479890f009e235c07c80f704a61f0a060c06916ca00e40348009004a0c8c20d8005017a0d0c33e86770d8e17e44f98d2300822bdc07b841b017a13c42a3859f01be355c0cc8de31242232446b811d00fe243a05ec001180d0096191841b000a009405e80bf9726354c56f40bd800a02ae58c841b0186000464b40258002307a004c025000a01a466283430cf217bc5fa803900122c32050c19918f20f8201cc0390636165c0d389d30d5100e603180391622012462780398576028403481a7007202ac0248a4f064a000400287090872136c0bc8b391cb619ec000859f120a290c56b40b180022a3a055c04915ed00e6034800513f202ac0248adf14be261c5a6803916a502ae0248b06814300140128cc5068619dc2fc81a71bc62ddc62b8c53151a275c4ed859f126a1bac48780f7036a01fc46b405f8002319201dc03b00be171c2df892480bf00ec48785bb1215011e68a82f10425009620e841b197d006e02f8c40802b31940008c6e800b001400a82fd08ba114425e801b019a14240d48025067202ac023808786f602f2023c4bd00360334002845d008e009428484b3067204ec2288e3502fe06a414580a1015609ec124873d1c26028a023c0050352) (ReplayFast.packedGroup 6 0x453d40b980022f82059c00117a102c60008a90815b000463340a98002316a051c00118d102860008b7a813f000463640998002333204ac001155902460008c18811b0004663408b8002323a040c001156501e60008a9e80c700044a240618002305202fc001181101760008c2a80b700045fc40598002308a026c00115fd012e0008c2880830004595403980022c82015c0011621009e2b580d880030004012c0630005001e02e8002800302c401c802b004a0004020819f00e2012c2fa871d000e013417480590081001e01580250082067c03885f50e3a012c02d8007062e1f1c1b184391d660402003c02b004a001c020819f00e217b42fc8001097a009c6aa8ce316522e9a02dc02b004a01040cf80710bea1c7402582e900b60c5c1b182310ce1016e060802b004a01040008d5518c9001e025800705d200ac0128041033e01c42fa871d0002013402cc7c70872113c22f84cb0b060c5c1b1842900420f7c4f08806809b00ac0128041033e01c42f78679000201340158025008235546a78cd0809b000466b8e8119b9001e0258817009600ac0128041000e0ba403587330bea1c7402686710112042c21385cd000201640d6882b00b628a46aa8a3480b7006400582e9124e126422786f680b300044dd8c1b1aaa3082026c2e90002307c4dd81ad1056002c0268cd5062e363a026c0011aaa338a003c041005600940cf8007009501060008c610096119c020802b004a0004587800117ee0c9415f404b814200ae0008a8f009600ac193804d0146124401c402b809601340ea80eb00550136000804d151d015e2cf88b2809b00040268b0e809f05746ce404d809600040028c6300020c9458187091c2e066c21c835313662fda025c0011882013402580250c6e013c2c580010596143c0048c6480a301ac0a6404f800200946308001010a2c3a025c6370096009401c80bb0091012e026804b004a18dc01c80c1009e143c165808f03ca002409f800100a203a45f3405180de17bc33c8e8118f9013e060800103ca336474086790bde38540a38be4809b009402480388097009402580850582000459b8b3d050a051c575404b810a01344fb82c100022cf44b5896f15ae396c03387091c2e19e41a28d090d3e0f2a01fc55f01b5001e4218006806b143c0044025814200946d880c0800f001c0384029806a0b7422b838705b1009606b80a1004a00a401f80010fda2cfc21c8bb2807f00a440b84a7000200cc1b587ed0dd210e46e681a1184200fc5df40298f7e028a012c0250051011e43287ec804b0094022c637017500a60508029004a205c01c8005000218ac1b98c64805302840008045005100fe074803e808b0004064804501d21dd45b0404580022e9c01fc41d0b0e011a014cba5000a2e8a013c03f173d000e013800305d61fb4246830b0eed007e00f8c84804f009c06b8c43004f009c7798028804f009c016c0a1189d009e01380391622009e0148027011600b2013c029004e00040228e2117ee02e40008d5318ca106c62f4045808a00a4013800117ee00a40138001000a1e1403885f10cc617d438e8c61156e00a2013c02717f2012c0028e2118da31bc02b8b7a809731ac222842901a500b621480030472192c09482b500c20bbc02880c50d0900ae0008b788053000c015802d014200a201fccd30e6617b42fc85f50d8e1d4c513803f19a500de0cf804b00e100b601b802900022cdc0148001006e02640168b9e806f00a401c803700d200dc0028029000201645d38ba5009e2daa02cc0290002017c1bb8bf6808b14440014037813200a401b8001174617545b54037813200043c28d57083a33842ea8c20805b000402c8c1a8053313c781802880570114045802b1d1d00a6588802d0052009c5bd80370059015e05f8c68806f001403885ed0bf200dc636402d8132319c6378c6b0b0e00b440d8d58809717d406685ec805b02040cd8c268007000c6cd802d01ae000c02b8015001200b464780031b02001464e81ed1716010c1968b211a3617ec2f7807100de06640258e730b2e326202bc003002a0024016800500ae000464b8e210002301c6488de10cf217bc58f80b300e1015e621802d8006366c0018015001238840018069005a000400a800300123604002805715ae2dac5cf8ba5009f10740274057805a00540018009000237a4587800100b2015c60d405983363b5202bc327000210741bb8ebd01d22efa016c00300d22c440018015001236045bd8003002a00246f4802d0bda17e402d80378366246c6918c19006e18e4755402d80de36240774003805a03b400185df00ae205c0014057802a015c01680030b1e000459d8ba3183a0ddc6694057805a31aa025c0e9158e2f42016c003102e000c2ef8057005a02f402b802d0096000c2c7801500ae00b40d0800117120dcc6484057988600b601680150006163c17585df00ae01645678b01064e03940564059833a005402b800305d6163c0168095000202b41938ad680af000c01680151aaa0004063402d8102000c17580908007000c01680e3013200b402b801f0005015e001802d009626740018015005a00045c4800100ae355c0d08c0680af000420a841d1922301c0d0844501a500b601680a30005013e1928d52805b000c050802d0072000a016c0150006353c0cf80710be2))) (q (ReplayFast.packedGroup 6 0x47c068803d1ac638542f685f10cd617a4331800a806300ac00884270222360405880310172358c01480c1004e01ba018ce15015200a62f6866b1b0202c40858427081a0dc44994007800e0046159801a800f00140858427081a34841de830f081e1734159801d0472001c008802901a203ac05281a909b90046002800701323604058804b1ac6047a003c0050ad2042c2138d21074a04442078d810162001c008816f01220164060804d01d238542f685f10bd2198c0194007804e15a42138d21077a042c206801d081e08e401485cd05660cdc00380eb01ae010406980db0b0e00c2013c569084e34841de810b081a00742078239005204442e682b3066e001c07580d702620102008c0110486042c213840d06fe173411c80f31acd004601b80390216109c206837f0022044469085cd04720cdc1f58d9d006a233447788f911ee02dc0134039884e0ae46b340118216109c2e682b30472360419b823b0022097c6b340378216109c206837f0b9a0acc6c08239066e236411d801104c2097c01d80148023013c124400b92660b9468e82cf05a2056415b40058472109c01b85a9021617340028011003a002a01bc10b0b9a00140088d21077a0eec0054005800a1bc4011c0eb00590046378800501d600b408584270b9a022400e823910ca004200cc023006d0046085801d011208e421385cd1056004419b82e91b4204cc16d82fd081e11d420589f100f5004621385cd0022219423c8132801700640058865124e1bdc0994033858600f403280cf0c2603044d0806107ba399c1678097006500260048014806f00e408b811c806b15fc74a400180020282019c66b06ae0d541608119009612b41958e8b1266191c753846d0756039a018c19f00650006000802a800f08ac6af8053016a1152000c031004a001c71080ad004a0004058400d86d60032000c0750062000402487bf0059000600d8001004a001c59485fb0bde38546f480c6806300d401280070062080c0164035806a01d40934035821a000419981b3033e0fdc0ea8025006d00ce0398d0d13e900c6056810d004a001c00080671bd200bc2f680c7075a2a04054402f9c2a031a011c1250035001e05180b10046394c2fd85ef000e00c4139802e8047008c06340078046031c05880a30062394c49185fb00b217bc70080fd0f7e028c05889230062016472985fb0bde380407e8d89020a143c00340318146008c77980c7124602b2011c023014500be077810c8047008c000809d00ea024c27280e10b6613940e780150256015a011c0150eea00d400140218a8e1524173811a80270ba418b84290f8e0d8c21c844f08be008435e84c8800f002407d40018002027a001c12d00550006002810d000600041b5842704f200cc15e82e9007e249c1cd837f06d600cc15e842704f23b9419a82e913421fb41d182fd10ca122403e85a900d90006021802b005e000c3bb8055000e03e400080e906d60ba407b800f0b0e0e6c20a8d14800f015407a80030eee005c003809b00460dac0f38033057a00bc03a82e913421fb417c82ff001e0e7c2a5848908f600c43218093002622b202ac02f018d010e6d88002805f1dd4001c02d015200ac017800509ca143400189c100aa37a410b805f0086045407e80c51ac603a4041405f820604040768079020a02cc2ea847e80ab00ac017850d000600142728055008604540558d630212044a021c043065a0b04033819f0e6638e46be8d5d0bda14cc21d81af0cd6033c16f8e5713be0d1c35a80d50d561dec32385630d45015601780050a1a00ac625810900be03b2017c005005d00c62af847b037d00be01680af005e109c186802b00ea000c04984270252048415680f10062029c02f87330bea17b43a985f91b72025406e8090806300c422889a3026900be0158075015e000c0498015005e085c02a80e501b6038c043801f01b2035c399819f114e161c2f688b107ee231c2fc827d035e36e403f88b880ab00ac05780750006024c10b801500aa042404080a7821e044c0768115008635ba040c0150006024c04085871152231c07480a7016604dc05d405f8baa017a084c02b00ea000c0498217158e35c41a98139021203f4062841907b104e671c819f003502be01580af005900be03a832d005d04de060888901710206001810501020164444808c826b3b9400280551de608ac291831d1abe0efa093c049003501e60018078822f067c01540ef824e01c201bc037022d021e00180ee80531544014407f816e01fa00ec3bb010d003e00e800e82670ba424c4125833e0432031c0e900e500de03c8063024a00dc08a413181d20322097c88f0cd904b60868085005900060008232825700040f6412780023a62092c0011281048e0008a3e823f00045a2411d80022d0a08dc0011449046600089b6822f000452b411580022ad2089c001184d043e0008cca821b00046354109800233b2083c001193904160008c988207000450541018002282207fc001168103f60008ce681f7000467540f98002339207bc00119e103be0008aa881cb000450d40e38002287a06dc001197103660008caa81af000465b40d3800232f2068c001197503360008ce88197000467940c980022f62063c001178d03160008bec818700045f740c180022f0205fc00117d102f60008bf08177) (q (ReplayFast.packedGroup 4 0x68400780b90132036425382e910ee1d1c2f680630119003e01581a1010a0044003800f018603441d88db1019a032c07484190029003e000802b034202140478007094e003c06482170ebe035c2f68062801f129c0158065000e003c3f68db1087202fc05e8ea70d72174a007c00105d200ac047800503aa18dc3af86b90bda004c03980e90eee0dac4d08123002e026c007839f05f208ba00ac5870445004600280a2801b205c016400b83aa0112003c14700010016000802b000a027c159801b000a002c6c080b1056600340088007054a15d401680df015200bc063832b002a0dba00ccd6300b5005617985f10cc617b4335803d05a2358c167802100ed004607580db01a6034400f8041033e161c253877a801b001400582b3066e001c006857900d60ef46ba8019005601c42fa871d021a0054697809e801b001c00e854d0472011a005c00b040602b2005c00b001a0acc082400d802200141d984250e9e0dc415981070116007c00680ea802308e40f280788017002c056400d863604bc499400b83aa008c002823900a1001e0028d810ad202c4008800701fe033404680291ac601bc0138058800f00142138d21077a08e408585cd003a0acc0038511001a00440858005084e0acc0038511097a10341b881111b0202c401880990186) (ReplayFast.packedGroup 2 0x548001001a000a000c00300d20002001c0050056009400c80b08003000400180ea800b006c001c0010016001c00187bf0219000e00280030a1e0022003c007058602a2003c011000e003c05480c7005612f40968db1076200ac032836b0fda104421c805d009601645e585d2801f00ac0428011000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22425 : (runProg 6 (evenMask 217) (s22425,get4 s22425 0) p22425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h52 h56 h70 h74 h80 h85 h94 h99 h104 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u76 := (R u108 (R u80 (R u74 Z604 74) 80) 108)
  have u78 := (R u94 (R u80 (R u74 Z709 74) 80) 94)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22425 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4476 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1250,Z6456,Z1250,Z1250⟩,⟨Z2418,(R (R Z7499 u21 21) u85 85),Z2418,Z2418⟩,Z3401⟩,⟨⟨Z347,Z4688,Z347,Z347⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z6798 u104 104),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R u116 Z2680 116),(R (R (R Z7632 u21 21) u85 85) u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3708⟩,⟨⟨(R u80 Z753 80),(R Z5490 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1893 101),(R Z6953 u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2855,(R Z3984 u8 8)⟩,⟨⟨(R u116 Z1022 116),(R Z6091 u70 70),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2209,(R (R Z7104 u21 21) u85 85),Z2209,Z2209⟩,Z3155,Z4246⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1330 u10 10) u30 30),Z6564,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7538 u99 99) u128 128),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3489⟩,⟨⟨(R u65 Z443 65),Z4728,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1586 91),Z6823,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2697 116),Z7675,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3775⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R Z5849 u56 56),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u37 Z1959 37),(R (R Z6974 u70 70) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2941 121),(R Z4016 u8 8)⟩,⟨⟨Z1114,(R Z6261 u104 104),Z1114,Z1114⟩,⟨(R u108 (R Z2274 u76 76) 108),(R Z7140 u99 99),(R u108 (R Z2274 u76 76) 108),(R u108 (R Z2274 u76 76) 108)⟩,Z3221,Z4296⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4573 u36 36) u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1385 91),(R Z6618 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2558,(R (R (R Z7569 u21 21) u85 85) u99 99),Z2558,Z2558⟩,Z3564⟩,⟨⟨(R u91 Z554 91),(R (R Z4867 u8 8) u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6873 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2771,Z7756,Z2771,Z2771⟩,Z3817⟩,⟨⟨(R Z904 u2 2),(R Z5997 u104 104),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7010 u70 70) u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2982 121),(R Z4048 u8 8)⟩,⟨⟨Z1182,Z6382,Z1182,Z1182⟩,⟨(R u101 Z2320 101),(R Z7312 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3276,(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4642,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u91 Z1429 91),(R (R Z6730 u70 70) u128 128),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u116 Z2583 116),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3633⟩,⟨⟨(R Z665 u78 78),(R (R Z5144 u56 56) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1787 u36 36),(R (R Z6900 u70 70) u128 128),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2804,(R (R Z7795 u99 99) u128 128),Z2804,Z2804⟩,Z3863⟩,⟨⟨(R u91 Z980 91),(R Z6053 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2150 74),(R Z7059 u99 99),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3105,(R Z4148 u78 78)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z6414 u21 21) u85 85) u99 99),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2377 u78 78),(R (R Z7362 u99 99) u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3339,Z4400⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4504,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1254,(R Z6461 u104 104),Z1254,Z1254⟩,⟨Z2429,(R Z7504 u104 104),Z2429,Z2429⟩,Z3433⟩,⟨⟨Z352,Z4702,Z352,Z352⟩,⟨Z1553,(R Z6805 u128 128),Z1553,Z1553⟩,⟨(R u116 Z2684 116),Z7647,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3719⟩,⟨⟨(R u80 Z758 80),(R Z5734 u56 56),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 Z1897 101),(R (R Z6958 u70 70) u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u116 Z2886 116),(R Z3990 u8 8)⟩,⟨⟨(R u116 Z1028 116),(R (R Z6097 u70 70) u128 128),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u108 Z2252 108),(R Z7109 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3183 u30 30),Z4260⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4544,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z6578 u99 99),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7544 u104 104),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3509⟩,⟨⟨(R (R (R u74 Z507 74) u76 76) u78 78),(R (R (R Z4764 u8 8) u56 56) u78 78),(R (R (R u74 Z507 74) u76 76) u78 78),(R (R (R u74 Z507 74) u76 76) u78 78)⟩,⟨(R u91 Z1597 91),(R Z6840 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2706 37),Z7685,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3784⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z5890,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u37 Z1969 37),(R (R Z6992 u70 70) u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2949 57),(R Z4026 u8 8)⟩,⟨⟨(R u94 Z1139 94),Z6353,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z2281 37),(R Z7146 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3251,Z4304⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4580 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1393 91),(R Z6686 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2562 u52 52),(R (R Z7575 u21 21) u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3575⟩,⟨⟨(R Z560 u76 76),(R (R Z4900 u8 8) u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6881,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2778 u38 38),(R (R Z7771 u99 99) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3830⟩,⟨⟨Z930,Z6008,Z930,Z930⟩,⟨(R u57 Z2070 57),(R Z7022 u70 70),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4080 u76 76)⟩,⟨⟨Z1194,Z6392,Z1194,Z1194⟩,⟨Z2332,(R (R Z7329 u21 21) u85 85),Z2332,Z2332⟩,(R Z3285 u56 56),Z4364⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4656,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 Z1476 94),(R Z6739 u99 99),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2587,(R (R (R Z7607 u21 21) u85 85) u104 104),Z2587,Z2587⟩,Z3641⟩,⟨⟨Z680,(R (R Z5174 u56 56) u78 78),Z680,Z680⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6922 u70 70),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2824,(R Z7806 u104 104),Z2824,Z2824⟩,Z3868⟩,⟨⟨Z992,(R Z6064 u70 70),Z992,Z992⟩,⟨(R u108 Z2157 108),Z7085,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3117 57),(R (R Z4173 u56 56) u78 78)⟩,⟨⟨Z1231,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1231,Z1231⟩,⟨(R Z2381 u78 78),(R Z7371 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3353,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4516 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6472,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2433,Z7510,Z2433,Z2433⟩,Z3439⟩,⟨⟨(R u80 Z396 80),(R Z4712 u56 56),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u27 Z1560 27),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2688 116),(R Z7654 u99 99),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3743⟩,⟨⟨Z765,(R Z5754 u36 36),Z765,Z765⟩,⟨(R u101 Z1902 101),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z2909 u104 104) u128 128),(R Z4000 u8 8)⟩,⟨⟨(R u116 Z1033 116),(R (R Z6120 u21 21) u85 85),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z2260 108),Z7115,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3201,Z4272⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4552,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u27 Z1365 27),(R Z6582 u99 99),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u57 Z2499 57),Z7555,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3538⟩,⟨⟨(R (R (R u74 Z511 74) u76 76) u78 78),(R (R Z4809 u8 8) u56 56),(R (R (R u74 Z511 74) u76 76) u78 78),(R (R (R u74 Z511 74) u76 76) u78 78)⟩,⟨Z1624,(R (R Z6855 u99 99) u128 128),Z1624,Z1624⟩,⟨(R Z2722 u21 21),(R Z7738 u99 99),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3791⟩,⟨⟨(R Z878 u85 85),Z5975,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1973 37),(R Z6998 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2953 57),(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z1156,(R Z6366 u99 99),Z1156,Z1156⟩,⟨(R u37 Z2291 37),Z7160,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3260 u128 128),Z4316⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z4588 u36 36),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1399 27),(R Z6719 u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u116 Z2571 116),(R (R Z7591 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3589⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4981 u36 36) u76 76),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z6888 u21 21) u70 70) u85 85),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2792,(R Z7782 u99 99),Z2792,Z2792⟩,Z3840⟩,⟨⟨Z934,(R Z6032 u70 70),Z934,Z934⟩,⟨Z2112,(R Z7028 u70 70),Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121),(R Z4096 u76 76)⟩,⟨⟨(R Z1198 u85 85),(R Z6400 u128 128),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2342,(R Z7335 u104 104),Z2342,Z2342⟩,Z3319,Z4378⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4664,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u94 Z1528 94),(R Z6747 u128 128),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2616 u52 52),(R (R Z7618 u21 21) u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3649⟩,⟨⟨Z724,(R Z5218 u56 56),Z724,Z724⟩,⟨(R u37 Z1879 37),(R Z6929 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2831 u56 56),(R (R Z7811 u104 104) u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3881⟩,⟨⟨Z1003,(R (R Z6068 u70 70) u99 99),Z1003,Z1003⟩,⟨Z2170,Z7092,Z2170,Z2170⟩,(R u121 Z3132 121),Z4192⟩,⟨⟨Z1236,(R (R Z6429 u21 21) u85 85),Z1236,Z1236⟩,⟨Z2388,(R (R Z7376 u104 104) u128 128),Z2388,Z2388⟩,Z3375,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6536 u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2438,(R (R Z7531 u99 99) u104 104),Z2438,Z2438⟩,Z3462⟩,⟨⟨(R Z429 u10 10),(R Z4718 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1570 27),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2692 116),(R Z7661 u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3756⟩,⟨⟨(R u80 Z812 80),(R (R Z5785 u36 36) u56 56),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u101 Z1937 101),(R (R (R Z6969 u21 21) u70 70) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2928 57),(R Z4008 u8 8)⟩,⟨⟨Z1095,Z6237,Z1095,Z1095⟩,⟨(R u108 Z2270 108),Z7134,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3205 u128 128),Z4284⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4566 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1378 91),(R (R Z6600 u99 99) u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2541,(R Z7560 u128 128),Z2541,Z2541⟩,Z3546⟩,⟨⟨(R u27 Z522 27),(R (R Z4855 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R (R Z6862 u104 104) u128 128),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u101 Z2738 101),(R Z7745 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3810⟩,⟨⟨Z890,Z5990,Z890,Z890⟩,⟨(R u101 Z2000 101),(R (R Z7004 u70 70) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2976 121),(R Z4038 u8 8)⟩,⟨⟨(R Z1170 u21 21),(R Z6372 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2311 101),(R Z7172 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3268,(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4624,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u27 Z1403 27),(R Z6725 u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u116 Z2578 116),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3613⟩,⟨⟨Z621,(R (R Z5084 u56 56) u78 78),Z621,Z621⟩,⟨Z1761,(R Z6895 u70 70),Z1761,Z1761⟩,⟨Z2800,(R Z7788 u99 99),Z2800,Z2800⟩,Z3859⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6049 u21 21) u70 70) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7035 u70 70) u128 128),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R (R Z3076 u44 44) u52 52),(R Z4114 u76 76)⟩,⟨⟨Z1203,(R (R Z6410 u21 21) u85 85),Z1203,Z1203⟩,⟨(R Z2351 u38 38),(R Z7354 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3331,Z4388⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4672,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 Z1537 94),(R Z6770 u99 99),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2646 u99 99),(R (R Z7624 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3690⟩,⟨⟨Z744,(R Z5414 u56 56),Z744,Z744⟩,⟨(R u101 Z1889 101),(R Z6947 u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2841,(R Z3894 u8 8)⟩,⟨⟨(R Z1014 u52 52),(R Z6081 u70 70),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z2194 u44 44),(R (R (R Z7098 u21 21) u85 85) u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3142 121),Z4228⟩,⟨⟨Z1246,(R (R Z6441 u21 21) u85 85),Z1246,Z1246⟩,⟨Z2401,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2401,Z2401⟩,Z3382,(R Z4456 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4486,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1251,(R Z6458 u99 99),Z1251,Z1251⟩,⟨Z2420,(R (R (R Z7500 u21 21) u85 85) u128 128),Z2420,Z2420⟩,Z3403⟩,⟨⟨Z348,Z4692,Z348,Z348⟩,⟨(R u94 (R Z1549 u78 78) 94),Z6800,(R u94 (R Z1549 u78 78) 94),(R u94 (R Z1549 u78 78) 94)⟩,⟨(R u116 Z2681 116),(R Z7643 u99 99),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3713⟩,⟨⟨(R u80 Z754 80),(R Z5504 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1894 101),(R Z6954 u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2856,(R Z3985 u8 8)⟩,⟨⟨(R u116 Z1025 116),(R Z6092 u70 70),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z2222 u99 99),(R (R Z7105 u21 21) u85 85),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3158,Z4248⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4538 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1331 u10 10),(R (R Z6570 u99 99) u104 104),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2462 108),(R Z7540 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3491⟩,⟨⟨(R u65 Z447 65),Z4730,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1590 91),Z6826,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2699 116),Z7676,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3776⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5869 u56 56),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u37 Z1960 37),(R Z6976 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2945 121),(R Z4020 u8 8)⟩,⟨⟨(R u94 Z1132 94),Z6273,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u108 (R Z2275 u76 76) 108),(R Z7142 u99 99),(R u108 (R Z2275 u76 76) 108),(R u108 (R Z2275 u76 76) 108)⟩,Z3225,(R Z4298 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4574 u36 36) u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1387 91),(R Z6620 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2559,(R (R (R Z7570 u21 21) u85 85) u104 104),Z2559,Z2559⟩,Z3570⟩,⟨⟨(R u91 Z555 91),(R (R Z4885 u8 8) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6875,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7760,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3818⟩,⟨⟨(R Z906 u2 2),(R Z5998 u104 104),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7013 u70 70) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4060 u76 76)⟩,⟨⟨Z1183,Z6384,Z1183,Z1183⟩,⟨(R u101 Z2322 101),Z7317,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3277,Z4358⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4644,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1446 u76 76),Z6734,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨Z2584,(R (R (R Z7603 u21 21) u85 85) u99 99),Z2584,Z2584⟩,Z3635⟩,⟨⟨(R Z666 u78 78),(R (R Z5148 u36 36) u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1788 u36 36),(R Z6918 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2805,(R (R Z7796 u99 99) u128 128),Z2805,Z2805⟩,Z3864⟩,⟨⟨Z985,(R Z6055 u70 70),Z985,Z985⟩,⟨(R u108 Z2154 108),(R Z7060 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z3111 57),(R (R Z4152 u36 36) u78 78)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z6417 u21 21) u85 85) u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2378 u78 78),(R Z7365 u99 99),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3341,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6463 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2430,Z7506,Z2430,Z2430⟩,Z3434⟩,⟨⟨(R u80 Z384 80),Z4704,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u27 Z1554 27),(R (R Z6806 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2685 116),Z7649,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3721⟩,⟨⟨(R u80 Z759 80),(R Z5747 u56 56),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 Z1898 101),(R (R (R Z6959 u21 21) u70 70) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2889,(R Z3992 u8 8)⟩,⟨⟨Z1029,(R (R Z6099 u70 70) u128 128),Z1029,Z1029⟩,⟨(R u108 Z2254 108),(R Z7110 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3192,Z4264⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4546,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z6579 u99 99),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2488,(R (R Z7545 u104 104) u128 128),Z2488,Z2488⟩,Z3510⟩,⟨⟨(R (R (R u74 Z508 74) u76 76) u78 78),(R (R Z4774 u8 8) u36 36),(R (R (R u74 Z508 74) u76 76) u78 78),(R (R (R u74 Z508 74) u76 76) u78 78)⟩,⟨(R u91 Z1598 91),Z6845,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2708 37),(R (R Z7733 u99 99) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3786⟩,⟨⟨(R Z852 u21 21),(R (R Z5902 u21 21) u85 85),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u37 Z1970 37),(R (R Z6993 u70 70) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2950 57),(R Z4028 u8 8)⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z6355,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z2284 37),(R Z7147 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3257,Z4306⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4582 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1395 27),(R Z6713 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2563 u52 52),(R (R (R Z7577 u21 21) u85 85) u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3577⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z4917 u56 56) u76 76) u78 78),(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨Z1712,(R Z6882 u128 128),Z1712,Z1712⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7773 u99 99) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3833⟩,⟨⟨Z931,Z6009,Z931,Z931⟩,⟨(R u57 Z2074 57),(R Z7024 u70 70),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4082 u36 36) u76 76)⟩,⟨⟨(R Z1195 u85 85),Z6395,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2335,(R (R Z7330 u21 21) u85 85),Z2335,Z2335⟩,(R Z3288 u56 56),Z4366⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4658 u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u94 Z1483 94),(R Z6740 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2594,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2594,Z2594⟩,Z3642⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R (R Z5188 u56 56) u78 78),(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨(R u108 Z1859 108),(R (R Z6923 u70 70) u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2827 u56 56),(R (R Z7807 u104 104) u128 128),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3875⟩,⟨⟨Z995,(R (R Z6065 u70 70) u99 99),Z995,Z995⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7086 u99 99),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z3118 57),(R Z4180 u78 78)⟩,⟨⟨Z1233,(R (R Z6425 u21 21) u85 85),Z1233,Z1233⟩,⟨Z2382,(R Z7372 u104 104),Z2382,Z2382⟩,Z3359,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6473,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2434,(R Z7522 u99 99),Z2434,Z2434⟩,Z3441⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4714 u56 56),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u27 Z1564 27),(R (R Z6812 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2689 116),(R Z7655 u99 99),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3746⟩,⟨⟨Z768,(R Z5759 u36 36),Z768,Z768⟩,⟨(R u101 Z1903 101),(R (R (R Z6965 u21 21) u70 70) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2918 57),(R Z4002 u8 8)⟩,⟨⟨(R u116 Z1034 116),(R Z6134 u99 99),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z2261 108),Z7116,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u94 Z3202 94),(R Z4274 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4556 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u27 Z1369 27),(R (R Z6597 u99 99) u128 128),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u121 Z2523 121),(R Z7556 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3539⟩,⟨⟨Z512,(R Z4825 u8 8),Z512,Z512⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z6857 u104 104),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u101 Z2729 101),(R Z7739 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3792⟩,⟨⟨Z883,(R (R Z5977 u21 21) u85 85),Z883,Z883⟩,⟨(R u37 Z1974 37),(R Z6999 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2954 57),(R (R Z4034 u8 8) u56 56)⟩,⟨⟨Z1158,(R Z6369 u104 104),Z1158,Z1158⟩,⟨(R u101 Z2304 101),Z7161,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3262 u128 128),Z4326⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z4606 u56 56),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1400 27),(R Z6721 u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2573,(R (R Z7592 u21 21) u85 85),Z2573,Z2573⟩,Z3591⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),(R (R Z4992 u36 36) u76 76),(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨Z1755,(R Z6889 u70 70),Z1755,Z1755⟩,⟨Z2794,(R Z7784 u99 99),Z2794,Z2794⟩,Z3841⟩,⟨⟨Z935,(R Z6045 u70 70),Z935,Z935⟩,⟨Z2117,(R Z7029 u70 70),Z2117,Z2117⟩,Z3052,(R (R Z4106 u56 56) u76 76)⟩,⟨⟨(R Z1200 u85 85),(R (R Z6401 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2345,Z7340,Z2345,Z2345⟩,Z3321,Z4380⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4666,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u94 Z1530 94),Z6765,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2618 u52 52),(R (R Z7620 u21 21) u85 85),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3661⟩,⟨⟨Z735,(R Z5309 u56 56),Z735,Z735⟩,⟨(R u37 Z1880 37),(R Z6930 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,(R (R Z7817 u104 104) u128 128),Z2837,Z2837⟩,Z3883⟩,⟨⟨Z1006,(R (R Z6070 u70 70) u104 104),Z1006,Z1006⟩,⟨Z2181,(R Z7094 u128 128),Z2181,Z2181⟩,(R u121 Z3136 121),Z4212⟩,⟨⟨Z1237,(R (R Z6430 u21 21) u85 85),Z1237,Z1237⟩,⟨Z2389,(R (R Z7489 u21 21) u85 85),Z2389,Z2389⟩,Z3376,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4530,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1307,(R Z6537 u104 104),Z1307,Z1307⟩,⟨Z2443,(R Z7533 u99 99),Z2443,Z2443⟩,Z3463⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4720 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1572 27),Z6819,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2694 116),(R Z7664 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3762⟩,⟨⟨(R u80 Z813 80),Z5829,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 Z1939 101),(R (R (R (R Z6970 u21 21) u70 70) u85 85) u128 128),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2929 57),(R (R Z4009 u8 8) u36 36)⟩,⟨⟨Z1107,(R (R Z6241 u21 21) u85 85),Z1107,Z1107⟩,⟨(R u108 (R Z2271 u76 76) 108),(R Z7136 u128 128),(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,Z3211,Z4286⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4568 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1379 91),(R Z6605 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2547,Z7564,Z2547,Z2547⟩,Z3550⟩,⟨⟨(R u27 Z524 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z6869,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨(R u101 Z2740 101),(R Z7746 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3811⟩,⟨⟨Z894,Z5992,Z894,Z894⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R Z7006 u70 70) u99 99),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u121 Z2977 121),(R Z4040 u8 8)⟩,⟨⟨Z1173,Z6377,Z1173,Z1173⟩,⟨(R u101 Z2313 101),(R (R Z7307 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3270,Z4342⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4634 u56 56),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u27 Z1404 27),(R Z6726 u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u116 Z2579 116),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3616⟩,⟨⟨Z631,(R (R Z5098 u56 56) u78 78),Z631,Z631⟩,⟨Z1762,(R Z6896 u70 70),Z1762,Z1762⟩,⟨Z2801,(R Z7789 u99 99),Z2801,Z2801⟩,Z3860⟩,⟨⟨(R u27 Z954 27),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z2144 108),(R (R Z7036 u70 70) u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3077 u44 44) u52 52),(R Z4116 u76 76)⟩,⟨⟨Z1206,(R (R Z6411 u21 21) u85 85),Z1206,Z1206⟩,⟨(R Z2353 u38 38),Z7357,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3333,Z4392⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4678 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u94 Z1539 94),(R Z6771 u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2675 116),(R (R Z7625 u21 21) u85 85),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3691⟩,⟨⟨(R Z747 u16 16),(R Z5450 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 Z1890 101),(R Z6949 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2850,(R (R Z3974 u8 8) u76 76)⟩,⟨⟨Z1016,(R Z6083 u70 70),Z1016,Z1016⟩,⟨(R u108 Z2197 108),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3143 121),(R Z4238 u56 56)⟩,⟨⟨Z1247,(R (R (R Z6446 u21 21) u85 85) u128 128),Z1247,Z1247⟩,⟨Z2403,(R (R Z7495 u21 21) u85 85),Z2403,Z2403⟩,Z3384,Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1252,(R Z6459 u99 99),Z1252,Z1252⟩,⟨Z2425,Z7502,Z2425,Z2425⟩,Z3410⟩,⟨⟨Z349,(R Z4694 u56 56),Z349,Z349⟩,⟨(R u94 (R Z1550 u78 78) 94),Z6803,(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,⟨(R u116 Z2682 116),(R Z7644 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3716⟩,⟨⟨(R u80 Z755 80),(R Z5505 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 Z1895 101),(R Z6956 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2857,(R Z3986 u8 8)⟩,⟨⟨Z1026,(R Z6093 u70 70),Z1026,Z1026⟩,⟨(R u108 Z2250 108),(R (R (R Z7106 u21 21) u85 85) u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3161,Z4254⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4540 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1332 u10 10) u30 30),(R (R Z6571 u99 99) u104 104),(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R u80 Z2465 80),(R Z7541 u104 104),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3495⟩,⟨⟨(R u65 Z450 65),Z4732,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1592 91),Z6827,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,Z7679,Z2700,Z2700⟩,Z3780⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z5870 u56 56),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u37 Z1961 37),(R Z6977 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2947 57),(R Z4022 u8 8)⟩,⟨⟨Z1134,(R (R Z6349 u21 21) u85 85),Z1134,Z1134⟩,⟨Z2276,(R Z7143 u99 99),Z2276,Z2276⟩,Z3234,(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4576 u36 36) u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1389 91),(R (R Z6626 u104 104) u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2560,(R (R Z7572 u21 21) u85 85),Z2560,Z2560⟩,Z3572⟩,⟨⟨(R u91 Z557 91),(R (R Z4898 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6876,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7761,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3823⟩,⟨⟨(R Z908 u2 2),(R Z5999 u104 104),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7014 u70 70) u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4068 u76 76)⟩,⟨⟨Z1184,Z6389,Z1184,Z1184⟩,⟨Z2329,(R (R Z7320 u21 21) u85 85),Z2329,Z2329⟩,Z3280,Z4360⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4650,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z6735 u21 21) u85 85),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2585,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z2585,Z2585⟩,Z3637⟩,⟨⟨(R Z668 u78 78),(R (R Z5150 u36 36) u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1789 u36 36),(R (R (R Z6919 u21 21) u70 70) u85 85),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,(R Z7803 u104 104),Z2806,Z2806⟩,Z3866⟩,⟨⟨Z989,(R Z6061 u70 70),Z989,Z989⟩,⟨(R u108 Z2155 108),(R (R Z7082 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z3112 57),(R Z4162 u78 78)⟩,⟨⟨Z1229,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1229,Z1229⟩,⟨(R Z2379 u78 78),(R Z7367 u99 99),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3351,(R Z4406 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6469,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2431,Z7507,Z2431,Z2431⟩,Z3436⟩,⟨⟨Z385,Z4708,Z385,Z385⟩,⟨(R u27 Z1558 27),(R (R Z6808 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2686 116),Z7650,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3722⟩,⟨⟨(R u80 Z760 80),(R Z5748 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1899 101),(R (R (R Z6961 u21 21) u70 70) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u116 Z2892 116),(R Z3994 u8 8)⟩,⟨⟨(R u116 Z1030 116),(R (R Z6100 u70 70) u128 128),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z2255 108),Z7112,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u94 Z3193 94),Z4268⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4548,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z6580 u99 99),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R u57 Z2490 57),Z7552,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3512⟩,⟨⟨(R (R u74 Z509 74) u76 76),(R (R Z4780 u8 8) u56 56),(R (R u74 Z509 74) u76 76),(R (R u74 Z509 74) u76 76)⟩,⟨Z1606,(R (R Z6848 u99 99) u104 104),Z1606,Z1606⟩,⟨(R u37 Z2712 37),(R Z7735 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3787⟩,⟨⟨(R u65 Z859 65),Z5930,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1971 37),(R Z6995 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2951 57),(R Z4030 u8 8)⟩,⟨⟨Z1148,Z6362,Z1148,Z1148⟩,⟨(R u37 Z2285 37),(R (R Z7151 u104 104) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3258 u128 128),Z4308⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4584 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1397 27),(R Z6717 u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u116 Z2568 116),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3578⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),(R (R Z4948 u56 56) u76 76),(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6885 u70 70),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2781,(R (R Z7774 u99 99) u104 104),Z2781,Z2781⟩,Z3835⟩,⟨⟨Z932,(R Z6029 u70 70),Z932,Z932⟩,⟨(R u57 Z2076 57),(R Z7025 u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R Z1196 u85 85),(R Z6398 u128 128),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2336,Z7333,Z2336,Z2336⟩,(R Z3289 u56 56),Z4368⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4660 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1499 u85 85),Z6742,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2606,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2606,Z2606⟩,Z3644⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R Z5189 u56 56) u78 78),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨(R u116 Z1860 116),(R Z6926 u70 70),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2829 u56 56),(R Z7809 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3877⟩,⟨⟨Z1000,(R (R Z6066 u70 70) u99 99),Z1000,Z1000⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7087 u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 Z3123 57),(R Z4182 u78 78)⟩,⟨⟨Z1234,(R (R Z6426 u21 21) u85 85),Z1234,Z1234⟩,⟨Z2383,(R Z7374 u104 104),Z2383,Z2383⟩,Z3372,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6476,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2435,(R Z7523 u104 104),Z2435,Z2435⟩,Z3451⟩,⟨⟨Z406,(R Z4716 u56 56),Z406,Z406⟩,⟨(R u27 Z1565 27),(R (R Z6813 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2690 116),(R Z7657 u99 99),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3749⟩,⟨⟨Z776,(R (R Z5770 u36 36) u56 56),Z776,Z776⟩,⟨(R u101 Z1904 101),(R (R (R Z6966 u21 21) u70 70) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2924 57),(R Z4004 u8 8)⟩,⟨⟨(R u116 Z1035 116),(R Z6136 u99 99),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2263 108),(R Z7128 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u94 Z3203 94),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4560 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1372 27),(R (R Z6598 u99 99) u128 128),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2529 121),Z7558,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3543⟩,⟨⟨(R u27 Z515 27),(R (R Z4828 u8 8) u36 36),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u94 (R u80 Z1635 80) 94),(R Z6860 u104 104),(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,⟨(R u101 Z2732 101),(R (R Z7740 u99 99) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3801⟩,⟨⟨Z884,(R (R Z5978 u21 21) u85 85),Z884,Z884⟩,⟨(R u101 Z1998 101),(R (R Z7000 u70 70) u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2955 57),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z1167,(R Z6370 u104 104),Z1167,Z1167⟩,⟨(R u101 Z2307 101),Z7165,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3265,Z4328⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z4608 u56 56),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1401 27),(R (R Z6722 u70 70) u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2574,(R (R Z7594 u21 21) u85 85),Z2574,Z2574⟩,Z3593⟩,⟨⟨Z618,(R (R Z5019 u36 36) u76 76),Z618,Z618⟩,⟨Z1759,(R Z6891 u70 70),Z1759,Z1759⟩,⟨Z2795,(R Z7785 u99 99),Z2795,Z2795⟩,Z3854⟩,⟨⟨Z936,(R Z6046 u70 70),Z936,Z936⟩,⟨Z2122,(R (R Z7030 u70 70) u128 128),Z2122,Z2122⟩,(R (R Z3073 u44 44) u52 52),(R (R Z4108 u56 56) u76 76)⟩,⟨⟨Z1201,(R (R Z6402 u21 21) u85 85),Z1201,Z1201⟩,⟨Z2348,Z7341,Z2348,Z2348⟩,Z3322,(R Z4382 u36 36)⟩⟩,⟨⟨⟨Z300,Z4668,Z300,Z300⟩,⟨(R u94 Z1533 94),(R (R Z6766 u21 21) u85 85),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2621 116),(R (R Z7621 u21 21) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3663⟩,⟨⟨Z739,Z5345,Z739,Z739⟩,⟨(R u37 Z1885 37),(R (R Z6931 u70 70) u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,Z7835,Z2839,Z2839⟩,Z3884⟩,⟨⟨(R Z1011 u52 52),(R Z6077 u70 70),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z2188,(R (R Z7095 u21 21) u85 85),Z2188,Z2188⟩,(R u121 Z3137 121),(R Z4214 u36 36)⟩,⟨⟨Z1242,(R (R Z6432 u21 21) u85 85),Z1242,Z1242⟩,⟨Z2395,(R (R Z7491 u21 21) u85 85),Z2395,Z2395⟩,Z3378,(R Z4432 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4532,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1322,(R Z6538 u104 104),Z1322,Z1322⟩,⟨Z2449,(R Z7536 u99 99),Z2449,Z2449⟩,Z3465⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4724,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1580 91),(R Z6820 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2695 116),(R Z7665 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3763⟩,⟨⟨(R u80 Z823 80),(R Z5834 u56 56),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z6972 u70 70),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u121 Z2935 121),(R (R Z4010 u8 8) u36 36)⟩,⟨⟨Z1108,Z6245,Z1108,Z1108⟩,⟨(R u108 (R Z2272 u76 76) 108),(R (R Z7137 u99 99) u104 104),(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,Z3215,Z4288⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4570 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1383 91),(R Z6607 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2548,(R Z7565 u128 128),Z2548,Z2548⟩,Z3551⟩,⟨⟨(R u27 Z531 27),(R (R Z4865 u8 8) u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u80 Z1649 80),Z6871,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2753,(R (R Z7747 u104 104) u128 128),Z2753,Z2753⟩,Z3813⟩,⟨⟨Z896,(R Z5993 u99 99),Z896,Z896⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7007 u70 70) u99 99),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2978 121),(R Z4042 u8 8)⟩,⟨⟨Z1180,Z6379,Z1180,Z1180⟩,⟨(R u101 Z2316 101),Z7308,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3271,Z4344⟩⟩,⟨⟨⟨Z190,(R Z4636 u56 56),Z190,Z190⟩,⟨(R u91 Z1421 91),(R Z6728 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u116 Z2580 116),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3620⟩,⟨⟨Z640,(R (R Z5111 u56 56) u78 78),Z640,Z640⟩,⟨Z1763,(R Z6898 u70 70),Z1763,Z1763⟩,⟨Z2802,(R (R Z7790 u99 99) u128 128),Z2802,Z2802⟩,Z3861⟩,⟨⟨(R u91 Z967 91),(R (R (R Z6051 u21 21) u70 70) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2145 108),(R (R Z7055 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u116 (R u108 Z3092 108) 116),(R Z4128 u78 78)⟩,⟨⟨Z1212,(R (R Z6412 u21 21) u85 85),Z1212,Z1212⟩,⟨Z2367,Z7359,Z2367,Z2367⟩,Z3335,Z4394⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4682,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1541 94),(R (R Z6793 u21 21) u85 85),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2677 116),(R (R (R Z7626 u21 21) u85 85) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3694⟩,⟨⟨(R u80 Z751 80),(R Z5460 u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 Z1891 101),(R (R Z6950 u70 70) u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2853,(R (R Z3976 u8 8) u76 76)⟩,⟨⟨Z1018,(R Z6084 u70 70),Z1018,Z1018⟩,⟨(R u108 Z2200 108),(R (R Z7101 u21 21) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3144 121),(R Z4240 u56 56)⟩,⟨⟨Z1248,(R (R (R Z6448 u21 21) u85 85) u128 128),Z1248,Z1248⟩,⟨Z2406,(R (R Z7496 u21 21) u85 85),Z2406,Z2406⟩,Z3385,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4498 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1253,(R Z6460 u99 99),Z1253,Z1253⟩,⟨Z2427,(R Z7503 u99 99),Z2427,Z2427⟩,Z3432⟩,⟨⟨Z350,Z4700,Z350,Z350⟩,⟨(R u94 (R Z1551 u78 78) 94),Z6804,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u116 Z2683 116),Z7646,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3718⟩,⟨⟨(R u80 Z757 80),(R Z5582 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 Z1896 101),(R Z6957 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2858,(R Z3988 u8 8)⟩,⟨⟨Z1027,(R Z6095 u70 70),Z1027,Z1027⟩,⟨(R u108 Z2251 108),Z7108,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3172,Z4256⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4542,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1344 94),(R Z6577 u99 99),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7543 u104 104),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3508⟩,⟨⟨(R (R (R u74 Z506 74) u76 76) u78 78),(R (R (R Z4747 u8 8) u56 56) u76 76),(R (R (R u74 Z506 74) u76 76) u78 78),(R (R (R u74 Z506 74) u76 76) u78 78)⟩,⟨(R u91 Z1596 91),(R Z6839 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2703 37),Z7680,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3783⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z5871 u56 56),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u37 Z1962 37),(R Z6979 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2948 57),(R Z4024 u8 8)⟩,⟨⟨(R u94 Z1136 94),(R (R Z6350 u21 21) u85 85),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z2278 37),(R (R Z7144 u99 99) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3237,Z4302⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4578 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1391 91),Z6664,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2561,(R (R Z7573 u21 21) u85 85),Z2561,Z2561⟩,Z3574⟩,⟨⟨(R u91 Z558 91),(R (R Z4899 u8 8) u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6877 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7770 u99 99) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3824⟩,⟨⟨(R Z909 u2 2),Z6005,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u57 Z2067 57),(R (R (R Z7015 u70 70) u104 104) u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4078 u76 76)⟩,⟨⟨Z1193,Z6391,Z1193,Z1193⟩,⟨Z2330,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2330,Z2330⟩,Z3283,Z4362⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4652,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1470 u30 30),Z6736,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2586,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2586,Z2586⟩,Z3639⟩,⟨⟨(R Z669 u78 78),(R (R Z5155 u36 36) u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1791,(R Z6920 u70 70),Z1791,Z1791⟩,⟨Z2819,(R Z7805 u104 104),Z2819,Z2819⟩,Z3867⟩,⟨⟨Z990,(R Z6062 u70 70),Z990,Z990⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7083,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 Z3116 57),(R Z4164 u78 78)⟩,⟨⟨Z1230,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1230,Z1230⟩,⟨(R Z2380 u78 78),(R (R Z7369 u99 99) u128 128),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3352,(R Z4408 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4514 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6471,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2432,Z7509,Z2432,Z2432⟩,Z3437⟩,⟨⟨(R u80 Z387 80),(R Z4710 u56 56),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u27 Z1559 27),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2687 116),(R (R Z7652 u99 99) u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3724⟩,⟨⟨Z763,(R Z5749 u56 56),Z763,Z763⟩,⟨(R u101 Z1901 101),(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u116 Z2898 116),(R Z3996 u8 8)⟩,⟨⟨(R u116 Z1031 116),(R (R Z6117 u21 21) u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z2257 108),Z7113,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u94 Z3194 94),Z4270⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u74 Z1353 74),(R Z6581 u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u57 Z2493 57),Z7554,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3514⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R Z4803 u8 8) u36 36),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1615,(R Z6850 u99 99),Z1615,Z1615⟩,⟨(R u37 Z2714 37),(R Z7736 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3789⟩,⟨⟨(R u65 Z866 65),Z5965,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1972 37),(R Z6996 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57),(R Z4032 u8 8)⟩,⟨⟨Z1154,Z6364,Z1154,Z1154⟩,⟨(R u37 Z2290 37),Z7158,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3259 u128 128),Z4312⟩⟩,⟨⟨⟨Z141,(R Z4586 u36 36),Z141,Z141⟩,⟨(R u27 Z1398 27),(R (R (R Z6718 u21 21) u70 70) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u116 Z2570 116),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3579⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4962 u56 56) u76 76),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z6887 u70 70),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2790,(R (R (R Z7775 u99 99) u104 104) u128 128),Z2790,Z2790⟩,Z3839⟩,⟨⟨Z933,(R Z6031 u70 70),Z933,Z933⟩,⟨(R u121 Z2106 121),(R (R Z7026 u70 70) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4094 u76 76)⟩,⟨⟨(R Z1197 u85 85),(R Z6399 u128 128),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2341,(R Z7334 u99 99),Z2341,Z2341⟩,Z3317,Z4376⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z4662,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u94 Z1527 94),Z6745,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2613,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z2613,Z2613⟩,Z3645⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5204 u56 56),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6927 u70 70),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2830 u56 56),(R Z7810 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3880⟩,⟨⟨Z1001,(R (R Z6067 u70 70) u99 99),Z1001,Z1001⟩,⟨(R u74 Z2161 74),Z7089,(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3129,(R Z4184 u78 78)⟩,⟨⟨Z1235,(R (R Z6428 u21 21) u85 85),Z1235,Z1235⟩,⟨Z2386,(R Z7375 u104 104),Z2386,Z2386⟩,Z3373,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4526,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6534 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2437,Z7528,Z2437,Z2437⟩,Z3452⟩,⟨⟨(R u1 Z417 1),(R Z4717 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1566 27),(R (R Z6815 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2691 116),(R Z7658 u99 99),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3750⟩,⟨⟨(R u80 Z811 80),(R Z5772 u36 36),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u101 Z1936 101),(R (R (R Z6968 u21 21) u70 70) u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2926 57),(R Z4006 u8 8)⟩,⟨⟨Z1036,(R Z6139 u104 104),Z1036,Z1036⟩,⟨(R u108 Z2266 108),Z7131,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u94 Z3204 94),Z4280⟩⟩,⟨⟨⟨Z88,(R Z4564 u36 36),Z88,Z88⟩,⟨(R u27 Z1377 27),(R (R Z6599 u99 99) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2537,Z7559,Z2537,Z2537⟩,Z3545⟩,⟨⟨(R u27 Z518 27),(R (R Z4845 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u80 Z1640 80),(R Z6861 u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u101 Z2734 101),(R Z7742 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3805⟩,⟨⟨Z887,(R (R Z5980 u21 21) u85 85),Z887,Z887⟩,⟨(R u101 Z1999 101),(R (R Z7003 u70 70) u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2973 121),(R Z4037 u8 8)⟩,⟨⟨Z1168,(R Z6371 u104 104),Z1168,Z1168⟩,⟨(R u101 Z2310 101),(R Z7171 u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3267,(R Z4330 u36 36)⟩⟩,⟨⟨⟨Z186,Z4622,Z186,Z186⟩,⟨(R u27 Z1402 27),(R (R Z6723 u70 70) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2577,(R (R Z7595 u21 21) u85 85),Z2577,Z2577⟩,Z3595⟩,⟨⟨Z619,(R (R Z5053 u56 56) u76 76),Z619,Z619⟩,⟨Z1760,(R (R Z6892 u70 70) u99 99),Z1760,Z1760⟩,⟨Z2797,(R (R Z7786 u99 99) u128 128),Z2797,Z2797⟩,Z3858⟩,⟨⟨(R u27 Z941 27),(R Z6047 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2134,(R Z7034 u70 70),Z2134,Z2134⟩,(R Z3074 u52 52),(R Z4112 u76 76)⟩,⟨⟨Z1202,(R (R Z6409 u21 21) u85 85),Z1202,Z1202⟩,⟨(R Z2350 u38 38),(R Z7353 u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3327,(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4670,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 Z1535 94),Z6769,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u116 Z2627 116),(R (R (R Z7622 u21 21) u85 85) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3689⟩,⟨⟨Z742,(R Z5359 u56 56),Z742,Z742⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6946 u21 21) u70 70) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2840,Z7840,Z2840,Z2840⟩,Z3891⟩,⟨⟨(R Z1013 u52 52),(R Z6080 u70 70),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z2193 u44 44),(R (R Z7097 u21 21) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3138 121),Z4226⟩,⟨⟨Z1243,(R (R Z6438 u21 21) u85 85),Z1243,Z1243⟩,⟨Z2398,(R (R (R Z7492 u21 21) u85 85) u99 99),Z2398,Z2398⟩,Z3380,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4534,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1329 u30 30),(R Z6539 u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7537 u99 99),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3477⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4726,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1584 91),(R Z6821 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2696 116),Z7673,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3764⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R Z5847 u56 56),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1958,(R (R Z6973 u70 70) u99 99),Z1958,Z1958⟩,(R u121 Z2940 121),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z1111,(R Z6257 u99 99),Z1111,Z1111⟩,⟨(R u108 (R Z2273 u76 76) 108),(R Z7139 u99 99),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,Z3219,Z4292⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4572 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1384 91),(R Z6608 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2551,(R (R Z7568 u21 21) u85 85),Z2551,Z2551⟩,Z3563⟩,⟨⟨(R u91 Z550 91),(R (R Z4866 u8 8) u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1659,Z6872,Z1659,Z1659⟩,⟨Z2760,Z7754,Z2760,Z2760⟩,Z3816⟩,⟨⟨Z901,(R Z5994 u99 99),Z901,Z901⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z7008 u70 70) u99 99) u128 128),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2979 121),(R Z4044 u8 8)⟩,⟨⟨Z1181,Z6380,Z1181,Z1181⟩,⟨(R u101 Z2317 101),(R Z7311 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3274,(R Z4354 u56 56)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4640,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u91 Z1425 91),(R Z6729 u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u116 Z2581 116),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3632⟩,⟨⟨Z643,(R (R Z5134 u56 56) u78 78),Z643,Z643⟩,⟨(R Z1786 u36 36),(R Z6899 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2803,(R Z7794 u99 99),Z2803,Z2803⟩,Z3862⟩,⟨⟨(R u91 Z977 91),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7058,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u116 (R u108 Z3098 108) 116),(R Z4146 u78 78)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z6413 u21 21) u85 85) u99 99),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2376,(R Z7361 u128 128),Z2376,Z2376⟩,Z3337,Z4396⟩⟩,⟨⟨⟨Z334,Z4684,Z334,Z334⟩,⟨(R u94 Z1544 94),Z6794,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2678 116),(R (R (R Z7631 u21 21) u85 85) u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3696⟩,⟨⟨(R u80 Z752 80),(R (R Z5469 u36 36) u56 56),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u101 Z1892 101),(R (R Z6951 u70 70) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2854,(R (R Z3980 u8 8) u78 78)⟩,⟨⟨(R u116 Z1019 116),(R Z6089 u70 70),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z2203 108),(R (R Z7102 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3150 121),Z4244⟩,⟨⟨Z1249,Z6454,Z1249,Z1249⟩,⟨Z2414,(R (R Z7498 u21 21) u85 85),Z2414,Z2414⟩,Z3390,Z4472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22425 ok22425)
