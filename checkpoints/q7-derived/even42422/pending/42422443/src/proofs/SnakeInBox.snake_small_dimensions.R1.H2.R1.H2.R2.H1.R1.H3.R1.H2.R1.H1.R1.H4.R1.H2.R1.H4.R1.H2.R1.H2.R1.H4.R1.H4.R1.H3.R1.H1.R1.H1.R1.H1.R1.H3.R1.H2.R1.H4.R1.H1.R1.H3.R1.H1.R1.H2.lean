import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s34100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 109962438311976) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 1071955128611618852) (lf 1925327) (lf 1925327)) (node (lf 7181459499) (lf 8191246166121964421146) (lf 7181459499) (lf 7181459499))) (node (node (lf 10268778629) (lf 3309935) (lf 10268778629) (lf 10268778629)) (node (lf 7449468943) (lf 1080959578549895196) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 5682236760618164142088) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 1044957166320730154) (lf 958563) (lf 958563))) (node (node (lf 14429708439) (lf 783713205909569566) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 8412724196293774934056) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 8117206980551277395980) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8707908158857985982556) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014032031887) (lf 123158725681248) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 806221308240166920) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681061) (lf 7674539167076483022862) (lf 130307497681061) (lf 130307497681061)) (lf 3227907))) (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 131953073520686) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989263) (lf 13289021510) (lf 6375989263) (lf 6375989263)) (node (lf 132507057873069) (lf 891802890870800420) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206988891270258698) (lf 3375485) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 167130062766124) (lf 1080969474154692636) (lf 167130062766124) (lf 167130062766124)) (node (lf 8120885333) (lf 8781343808202534502408) (lf 8120885333) (lf 8120885333)) (node (lf 2007157) (lf 8781541995173441486908) (lf 2007157) (lf 2007157))) (node (node (lf 120407194837147) (lf 1144021519011135528) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 7084387488397454164012) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862871) (lf 90169349013516) (lf 140202833862871) (lf 140202833862871)) (lf 16980549869)) (node (node (lf 1297089473536049180) (lf 1026938375871692886) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819226783) (lf 1112492471449255948) (lf 12819226783) (lf 12819226783)) (node (lf 61029808136231) (lf 1044913185855193102) (lf 61029808136231) (lf 61029808136231)) (lf 3162383))) (node (node (node (lf 106501) (lf 3178845) (lf 106501) (lf 106501)) (node (lf 3020251149) (lf 131955623657556) (lf 3020251149) (lf 3020251149)) (node (lf 22549241934) (lf 15838576691) (lf 22549241934) (lf 22549241934)) (node (lf 13503516619794991923246) (lf 8781541981979301953572) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13892837519) (lf 107212853936156) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025317) (lf 6346436652957855711262) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853203) (lf 8117414143935113560072) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 130856648556636) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237069837) (lf 109964250431534) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860061) (lf 900825490267832366) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338129) (lf 8117414146134136815628) (lf 6510338129) (lf 6510338129)) (lf 17114816735)) (node (node (lf 55528894308389) (lf 1144039662764933220) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 98415820488718) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 8117504219226196017166) (lf 66527500755045) (lf 66527500755045)) (lf 3326235))) (node (node (node (lf 10134560903) (lf 3408231) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 9371657643955939688476) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 990906279244038224) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017710) (lf 15838576682) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403111059) (lf 16107372611) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 900815594260381736) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 8781541966586139164680) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712016057) (lf 8560289158177139441734) (lf 16712016057) (lf 16712016057))) (node (node (lf 103364630364300) (lf 954870335869190202) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115557187741) (lf 131954818678848) (lf 106115557187741) (lf 106115557187741)) (node (lf 15369789603) (lf 8191291194421656813580) (lf 15369789603) (lf 15369789603)) (lf 16980582593)) (node (node (lf 125906229502117) (lf 109961633005596) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 891811142845382682) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 1044919782924959770) (lf 136904835899561) (lf 136904835899561)) (lf 3244331)))) (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 131952670867496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794187) (lf 114361222430762) (lf 1794187) (lf 1794187)) (node (lf 16846266603) (lf 8117504225823265783834) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490266249) (lf 3391859) (lf 13490266249) (lf 13490266249)) (node (lf 131404458745999) (lf 7896017197248293535772) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641372183) (lf 7305550239107557474312) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 108864268189756) (lf 2007267) (lf 2007267))) (node (node (lf 12349284502) (lf 774711499381112872) (lf 12349284502) (lf 12349284502)) (node (lf 12953526425) (lf 1080989266169593896) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 8781289767206029213708) (lf 53332690001951) (lf 53332690001951)) (lf 68727732019293)) (node (node (lf 855771350710796430) (lf 136352865214584) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 9127780360) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 738668407033200654) (lf 134706081079461) (lf 134706081079461)) (lf 3178761))) (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 1116994972370796602) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966989007) (lf 13960110160) (lf 14966989007) (lf 14966989007)) (node (lf 132507057823917) (lf 103365099356196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11611119757) (lf 3473789) (lf 11611119757) (lf 11611119757)) (node (lf 483379) (lf 1117002669220626460) (lf 483379) (lf 483379)) (node (lf 189124053827670) (lf 8117306057544056471560) (lf 189124053827670) (lf 189124053827670)) (node (lf 8389566565) (lf 122059079008326) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539944263818) (lf 878307491996762156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 900825490133614636) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610245099679) (lf 8707601870102859120652) (lf 122610245099679) (lf 122610245099679)) (lf 16980484285)) (node (node (lf 1335331) (lf 1026943873429831776) (lf 1335331) (lf 1335331)) (node (lf 4362592317) (lf 16577036300) (lf 4362592317) (lf 4362592317)) (node (lf 131407277777123) (lf 108861181181966) (lf 131407277777123) (lf 131407277777123)) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 1008923974476496982) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448521) (lf 15972810803) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735787) (lf 8707863092075386617892) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026924169) (lf 107214464548916) (lf 14026924169) (lf 14026924169)) (node (lf 1098979476296319140) (lf 8264916051025648255006) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846151899) (lf 108860778528776) (lf 16846151899) (lf 16846151899)) (node (lf 974951) (lf 129757942218856) (lf 974951) (lf 974951))) (node (node (lf 761885) (lf 131953072824366) (lf 761885) (lf 761885)) (node (lf 35738221912093) (lf 8265096203806836424750) (lf 35738221912093) (lf 35738221912093)) (node (lf 794717) (lf 120955675049996) (lf 794717) (lf 794717)) (lf 140204578824415)) (node (node (lf 88255274378863047984037892) (lf 1144040762276560998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 9530433550) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621353597059760168) (lf 8707854072781503954958) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3277089))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 103365704188044) (lf 8264898035527627112476) (lf 103365704188044) (lf 103365704188044)) (node (lf 1744981) (lf 999920075568562268) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 999907975236206634) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704687645) (lf 139651064201342) (lf 5704687645) (lf 5704687645)) (node (lf 1368215) (lf 900818892795314216) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 8781587002582412951560) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615723) (lf 8781695123058330501190) (lf 8389615723) (lf 8389615723))) (node (node (lf 990895282651873420) (lf 1116999922454822970) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138605) (lf 131955624050772) (lf 106115557138605) (lf 106115557138605)) (node (lf 8634112179769926238370) (lf 8191345237617185357836) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 16712081633)) (node (node (lf 8412526040113757855906) (lf 131951865561116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362699792520) (lf 1112519960179884058) (lf 114362699792520) (lf 114362699792520)) (node (lf 136904835670185) (lf 8117414153830718210074) (lf 136904835670185) (lf 136904835670185)) (lf 3211569)))) (node (node (node (node (lf 548871) (lf 3277117) (lf 548871) (lf 548871)) (node (lf 2751766537) (lf 109962706747436) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 129754385449002) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 8781587012478017601562) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 130854635823246) (lf 7084387479601361141788) (lf 130854635823246) (lf 130854635823246)) (node (lf 118211661586583) (lf 8707502788712033533960) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 127555966140476) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 878307491728326696) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 7084333445201925619756) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 7305604284502109274124) (lf 69825364451359) (lf 69825364451359)) (lf 14020088513050675347516)) (node (node (lf 999903581552427150) (lf 1008922877850550356) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341855) (lf 1112503466297262088) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867797004452) (lf 8117306060842591354894) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 131954281480256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 14765416540) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399415980) (lf 120957285662756) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9961448981879698046982) (lf 3408255) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1532083) (lf 8265105201110486532124) (lf 1532083) (lf 1532083)) (node (lf 6241869907) (lf 891787497708011528) (lf 6241869907) (lf 6241869907)) (node (lf 7852433461) (lf 120960238452816) (lf 7852433461) (lf 7852433461))) (node (node (lf 237595) (lf 131952938418187) (lf 237595) (lf 237595)) (node (lf 35738222026797) (lf 131954818514988) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 936825693676060684) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2089087)) (node (node (lf 6644129827) (lf 131956429316192) (lf 6644129827) (lf 6644129827)) (node (lf 532537) (lf 1044933529236733964) (lf 532537) (lf 532537)) (node (lf 128108608413863) (lf 127552879132686) (lf 128108608413863) (lf 128108608413863)) (lf 3227925))) (node (node (node (lf 1006706695) (lf 3277151) (lf 1006706695) (lf 1006706695)) (node (lf 4094009381) (lf 1117015863091724384) (lf 4094009381) (lf 4094009381)) (node (lf 16175079633) (lf 936857586157355078) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735759) (lf 1044938474622779434) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114358739894408) (lf 13423017995) (lf 114358739894408) (lf 114358739894408)) (node (lf 93696104730989123072213014) (lf 1080969474288910366) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 127552476479496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 8191291226307494019142) (lf 2023655) (lf 2023655))) (node (node (lf 4093878285) (lf 963877534721294388) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810925) (lf 1080987067548958766) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321437) (lf 130851279847436) (lf 15101321437) (lf 15101321437)) (lf 17114833121)) (node (node (lf 99517413499043) (lf 1144050657881211000) (lf 99517413499043) (lf 99517413499043)) (node (lf 118210990497927) (lf 936847138313863182) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608659625) (lf 8707908115977032499214) (lf 128108608659625) (lf 128108608659625)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3260781) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 7084324429206577840156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 761941) (lf 1071984266676387944) (lf 761941) (lf 761941)) (node (lf 16175194345) (lf 999913472794427434) (lf 16175194345) (lf 16175194345))) (node (node (lf 1243039680132431876) (lf 109964250284060) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 1515577) (lf 1080966176425066536) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 8560289124092278980616) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 8707854109065387671632) (lf 8523833403) (lf 8523833403))) (node (node (lf 6375596059) (lf 1026927930309902400) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472877) (lf 131956832010342) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 8707863078881247084556) (lf 59930162520101) (lf 59930162520101)) (lf 1144052860462170336)) (node (node (lf 8412526040113757855876) (lf 864778000074801182) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 647235) (lf 12013830180) (lf 647235) (lf 647235)) (node (lf 9150666052578913616040) (lf 114359544709146) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3326257)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 1116987275789402156) (lf 7046766601) (lf 7046766601)) (node (lf 6375989319) (lf 16577429564) (lf 6375989319) (lf 6375989319)) (node (lf 1639378441399517228) (lf 8781650062872800903194) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 4362461225) (lf 9297996768450533867548) (lf 4362461225) (lf 4362461225)) (node (lf 1108003719927611542) (lf 7674539163777948139528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 8117459208518689669180) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 1035935127954047016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124558541550665770) (lf 6862999537914772619308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 105785658228184424664121374) (lf 8559982881516640485388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980599005)) (node (node (lf 6510092319) (lf 1117009268907638868) (lf 6510092319) (lf 6510092319)) (node (lf 17114341567) (lf 1062947927477813256) (lf 17114341567) (lf 17114341567)) (node (lf 57731273482311) (lf 9529802766) (lf 57731273482311) (lf 57731273482311)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3195219) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 136352864862328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714383) (lf 14899634270) (lf 16040714383) (lf 16040714383)) (node (lf 69826438291535) (lf 130852890460196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044522893318) (lf 107213926793227) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094074917) (lf 1080989265364287516) (lf 4094074917) (lf 4094074917)) (node (lf 8255168603) (lf 1062924286098227208) (lf 8255168603) (lf 8255168603)) (node (lf 16980549861) (lf 130855843250256) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946378253) (lf 1135014320024813612) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504349) (lf 9298167914032467279916) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 1062926485121482764) (lf 1843297) (lf 1843297)) (lf 14093884496544902529086)) (node (node (lf 1017911383462019235) (lf 131956696973379) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 581699) (lf 1071933684510515212) (lf 581699) (lf 581699)) (node (lf 9076870068535266394278) (lf 8117459183229922230286) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195163))) (node (node (node (lf 2617368583) (lf 3375461) (lf 2617368583) (lf 2617368583)) (node (lf 7315365933) (lf 6420178592157042720796) (lf 7315365933) (lf 7315365933)) (node (lf 102157552558725185994768402) (lf 1112511167039520838) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773452495) (lf 13959299114) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 117660831645782) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 6420241649148895789096) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 8117459179931387346952) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121032761) (lf 8191345269503022563398) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914386186381) (lf 1116999922052169780) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899919622172) (lf 9298023803242437673012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913040483) (lf 8560181039900245147660) (lf 6913040483) (lf 6913040483)) (lf 17114734817)) (node (node (lf 125905692598437) (lf 783712107270357020) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 1071955127135223822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 7674584209669826576410) (lf 128108608430249) (lf 128108608430249)) (lf 3375401))) (node (node (node (lf 1188972292462395396) (lf 3211631) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3154468879) (lf 1080958479038251036) (lf 3154468879) (lf 3154468879)) (node (lf 14765695186) (lf 7305541231908302716936) (lf 14765695186) (lf 14765695186)) (node (lf 132507057856721) (lf 999920069864292394) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893331) (lf 131951865454620) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 1026930677478359080) (lf 4362543145) (lf 4362543145)) (node (lf 1008927827197329564) (lf 8781713103371979554824) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980598971) (lf 8707908152260916215888) (lf 16980598971) (lf 16980598971))) (node (node (lf 6375596047) (lf 1135014321366990912) (lf 6375596047) (lf 6375596047)) (node (lf 139100905906333) (lf 1080990369439334496) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745918501) (lf 6051225688587089690638) (lf 64328745918501) (lf 64328745918501)) (lf 1144050660901912768)) (node (node (lf 6912598055) (lf 131951999778846) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 990890335318802468) (lf 876635) (lf 876635)) (node (lf 8255283307) (lf 129752707727386) (lf 8255283307) (lf 8255283307)) (lf 3522869))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 90117) (lf 90117)) (node (lf 11745419399) (lf 963862689435271208) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 1466410) (lf 1794243) (lf 1794243)) (node (lf 8255266859) (lf 8560181047596826542106) (lf 8255266859) (lf 8255266859))) (node (node (lf 13490004101) (lf 3342703) (lf 13490004101) (lf 13490004101)) (node (lf 25841409253391) (lf 6862999529118679597084) (lf 25841409253391) (lf 25841409253391)) (node (lf 6376054867) (lf 6051171642093026263048) (lf 6376054867) (lf 6376054867)) (node (lf 1007715) (lf 1062971565098647594) (lf 1007715) (lf 1007715))) (node (node (lf 14429642887) (lf 109961767116830) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 8486511172588747358248) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 8190993956846249820172) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846119099) (lf 8781695135152958406748) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076303) (lf 125357748936804) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 806234502379896840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081112293) (lf 8559982882616152113166) (lf 134706081112293) (lf 134706081112293)) (lf 3318163))) (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 963872585039921210) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731087) (lf 13288529990) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639781) (lf 936838887815594020) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167130062766120) (lf 9298023790048298139676) (lf 167130062766120) (lf 167130062766120)) (node (lf 8120967255) (lf 6936714436824497684488) (lf 8120967255) (lf 8120967255)) (node (lf 8389599349) (lf 8781641074365243818044) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073901723) (lf 878297596391964716) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004373065261234) (lf 900822191598682156) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025162911) (lf 7305649320498383061004) (lf 123710025162911) (lf 123710025162911)) (lf 16980549853)) (node (node (lf 1297089473536049180) (lf 1035945575126450262) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325167) (lf 9395658764) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 1062927584633110542) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3195229) (lf 2483134469) (lf 2483134469)) (node (lf 7315234859) (lf 1117009266021957716) (lf 7315234859) (lf 7315234859)) (node (lf 184724396580942) (lf 15839158380) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538449985582) (lf 8117504231320823922724) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7600842271574514024582) (lf 86871620280350) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859460773) (lf 1080956280149180446) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846135515) (lf 8191201120230085984264) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 127558247841886) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569883) (lf 1026927929101942830) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977645) (lf 8412580084404233699374) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 8781496932788888633356) (lf 794719) (lf 794719)) (lf 17114718431)) (node (node (lf 55528894341157) (lf 131956831969382) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 846775145766289422) (lf 1859779) (lf 1859779)) (node (lf 57731273498665) (lf 8191291195521168441358) (lf 57731273498665) (lf 57731273498665)) (lf 3178785))) (node (node (node (lf 11208302727) (lf 3424615) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 6346436651858344083484) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 999913478498795600) (lf 14430134419) (lf 14430134419)) (node (lf 8855513644349823500462) (lf 15972810794) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 16107724952) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 8264925063722461151272) (lf 1564839) (lf 1564839)) (node (lf 105181121531399715726983196) (lf 8117504215927661133832) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1121531563521933496) (lf 8707863110767084290118) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120956816408716) (lf 1026927929907249210) (lf 120956816408716) (lf 120956816408716)) (node (lf 103916399665325) (lf 8265096213702441074752) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 8560226075896518934540) (lf 15772475619) (lf 15772475619)) (lf 16980517089)) (node (node (lf 125905692565637) (lf 954848893110747164) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 936847139119169562) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 1071941381091835930) (lf 128108474212521) (lf 128108474212521)) (lf 3309867)))) (node (node (node (node (lf 90119) (lf 3522875) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1116985076766146600) (lf 1384489) (lf 1384489)) (node (lf 1925259) (lf 120958292295722) (lf 1925259) (lf 1925259)) (node (lf 16040943843) (lf 8191291202118238208026) (lf 16040943843) (lf 16040943843))) (node (node (lf 7379454317793297612932) (lf 3424627) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 104465350049934) (lf 8264952078723155656732) (lf 104465350049934) (lf 104465350049934)) (node (lf 103367511432038389123694614) (lf 7674485120582419595272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 114361826410556) (lf 2007251) (lf 2007251))) (node (node (lf 101165338640520) (lf 878296496611885096) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 1080990365681238056) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 693631311247785996) (lf 69825498701903) (lf 69825498701903)) (lf 68727329366109)) (node (node (lf 999886538786652302) (lf 138551888470140) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341807) (lf 16577003528) (lf 4228341807) (lf 4228341807)) (node (lf 1099008067021611234) (lf 6936714440123032567822) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3211529))) (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468488) (lf 109964048924736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040730831) (lf 13959618640) (lf 16040730831) (lf 16040730831)) (node (lf 139104127590573) (lf 7305757420083579682852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 3539325) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 417827) (lf 8265096193911231774748) (lf 417827) (lf 417827)) (node (lf 189124053827668) (lf 8707601867903835865096) (lf 189124053827668) (lf 189124053827668)) (node (lf 8389566549) (lf 127556637229126) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618171440365453450) (lf 109964250415148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 1080969475228434476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 846753699786473484) (lf 140202699579551) (lf 140202699579551)) (lf 16980353213)) (node (node (lf 2885984291) (lf 1035951072684589152) (lf 2885984291) (lf 2885984291)) (node (lf 532543) (lf 936847138179645452) (lf 532543) (lf 532543)) (node (lf 128108608643271) (lf 114358739402766) (lf 128108608643271) (lf 128108608643271)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3162463) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 131955757875286) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948559) (lf 15973376110) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090799) (lf 8781650068370359042084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026907785) (lf 107214867202106) (lf 14026907785) (lf 14026907785)) (node (lf 1098981675319574692) (lf 1080958479172468766) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967070875) (lf 114358336749576) (lf 14967070875) (lf 14967070875)) (node (lf 974935) (lf 130857453863016) (lf 974935) (lf 974935))) (node (node (lf 4093878285) (lf 131954482987054) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311917) (lf 1080980470479093806) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321745) (lf 122055186694156) (lf 6510321745) (lf 6510321745)) (lf 9408965512754617893054)) (node (node (lf 88255274414894044026257412) (lf 136355549569144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736546106338197510) (lf 891811142040076302) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311464) (lf 8781641049076476379150) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3293473))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 129754989961380) (lf 1080956280014962716) (lf 129754989961380) (lf 129754989961380)) (node (lf 6241820755) (lf 1071977669606621276) (lf 6241820755) (lf 6241820755)) (node (lf 132507192107241) (lf 1044943972181000234) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243022086335774724) (lf 711654512359882780) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 2023591) (lf 1080962877890134056) (lf 2023591) (lf 2023591)) (node (lf 139103322218715) (lf 8191345235418162102280) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 8781713137456840015942) (lf 8389615707) (lf 8389615707))) (node (node (lf 120958896808076) (lf 1135014320964337722) (lf 120958896808076) (lf 120958896808076)) (node (lf 106115557138589) (lf 1026943873765376096) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 8707854071681992327180) (lf 1876069) (lf 1876069)) (lf 16712081601)) (node (node (lf 8412490009117514285188) (lf 1116978479696379932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747592) (lf 98417296883748) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150666052579048063176) (lf 8560136011600552755226) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244337)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 954857689203769388) (lf 7046766629) (lf 7046766629)) (node (lf 6376005711) (lf 130853897093162) (lf 6376005711) (lf 6376005711)) (node (lf 68726792429613) (lf 8191345245313766752282) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 1071961176664227982) (lf 900822190524940316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 6936669400828223897608) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 129754989428796) (lf 2056419) (lf 2056419))) (node (node (lf 32437673615379) (lf 109964250382376) (lf 32437673615379) (lf 32437673615379)) (node (lf 1531963) (lf 8264925065921484406828) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 7674539165976971395084) (lf 69825364418591) (lf 69825364418591)) (lf 14020088513050675216444)) (node (node (lf 8191210140077751713934) (lf 1026937276360065108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 990890333439754248) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260004) (lf 8191093037137563779086) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 116561655562324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893165199) (lf 14764925020) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930598572) (lf 122056797306916) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961593097067773902854) (lf 3441023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466531) (lf 9371909845535072895004) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 936823494652805128) (lf 8255152219) (lf 8255152219)) (node (lf 16712114405) (lf 122059750096976) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946378253) (lf 131952938606636) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026781) (lf 8265096202707324796972) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 990868890009813004) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 69827243663455)) (node (node (lf 11208532131) (lf 1117015865977405536) (lf 11208532131) (lf 11208532131)) (node (lf 12953559225) (lf 1062926485121556492) (lf 12953559225) (lf 12953559225)) (node (lf 131407143526599) (lf 129751902421006) (lf 131407143526599) (lf 131407143526599)) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 3020201997) (lf 131956697399396) (lf 3020201997) (lf 3020201997)) (node (lf 1080987069898670280) (lf 1112503470458011718) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203907735727) (lf 1062952873400696874) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13959807116) (lf 13423018123) (lf 13959807116) (lf 13959807116)) (node (lf 1515699) (lf 131954818400286) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 8560226107782356140102) (lf 2023639) (lf 2023639))) (node (node (lf 6241361933) (lf 1026927929504596020) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810909) (lf 1135039059170656302) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321425) (lf 7674737324360576057356) (lf 15101321425) (lf 15101321425)) (lf 17114833089)) (node (node (lf 125905692565667) (lf 711654513232298012) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044231) (lf 1112503466699915278) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404873) (lf 8781695092272004923406) (lf 132506789404873) (lf 132506789404873)) (lf 3260709))) (node (node (node (lf 1188972292462395396) (lf 3309933) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1433647) (lf 900814493943431196) (lf 1433647) (lf 1433647)) (node (lf 958549) (lf 1071986465699643500) (lf 958549) (lf 958549)) (node (lf 132507192074449) (lf 1044949469739221034) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981059645553131524) (lf 954870333855924252) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4362543157) (lf 900825489865179176) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 8707863076682223829000) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 8781641085360360095824) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080563215) (lf 1035935129564659776) (lf 2080563215) (lf 2080563215)) (node (lf 103915996946589) (lf 136355549610104) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745951333) (lf 8781650055176219508748) (lf 64328745951333) (lf 64328745951333)) (lf 1144052860462170304)) (node (node (lf 1368103) (lf 109961767223326) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 16577232932) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 120956614574106) (lf 1925227) (lf 1925227)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 89464347826474012186542088) (lf 864786796167823406) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449731143) (lf 891816092325429308) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441399468076) (lf 8781695098869074690074) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 4362444841) (lf 900825489059872796) (lf 4362444841) (lf 4362444841)) (node (lf 1108007568553853078) (lf 8117261021547782684680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 8191246184813662093372) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957988797898440714) (lf 131954482937896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 7084360466799689891884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424395685918) (lf 8707556834106585333772) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 16980598973)) (node (node (lf 6510092317) (lf 1135023667417153620) (lf 6510092317) (lf 6510092317)) (node (lf 12819325103) (lf 1112473779751305228) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616135) (lf 891790796242894862) (lf 61029942616135) (lf 61029942616135)) (lf 3260685))) (node (node (node (lf 872488965) (lf 3539287) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 138551888117884) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 16577708126) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 7674737337554715590692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671480967) (lf 13423370251) (lf 10671480967) (lf 10671480967)) (node (lf 7852171301) (lf 1080990364875931676) (lf 7852171301) (lf 7852171301)) (node (lf 6376087579) (lf 1071931485487185928) (lf 6376087579) (lf 6376087579)) (node (lf 16980549845) (lf 122060555403356) (lf 16980549845) (lf 16980549845))) (node (node (lf 4093878299) (lf 1144021519279570988) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 7084360467899201519662) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338141) (lf 1071933684510441484) (lf 6510338141) (lf 6510338141)) (lf 14093884496544902398014)) (node (node (lf 1351717) (lf 131956697751652) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1071955127001006092) (lf 680003) (lf 680003)) (node (lf 9076843046387410583718) (lf 8191246159524894654478) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244315))) (node (node (node (lf 4764852231) (lf 3391845) (lf 4764852231) (lf 4764852231)) (node (lf 7315234829) (lf 7895918118056491204636) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 1044943977214443590) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 14764703786) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 188435) (lf 123155503997024) (lf 188435) (lf 188435)) (node (lf 2023609) (lf 6862963506918730334248) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 8191246156226359771144) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872496543863466164280) (lf 8560280150977884684358) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230797) (lf 1135014320561684532) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899516968988) (lf 1080987067951611956) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7181475939) (lf 8707754992490189996044) (lf 7181475939) (lf 7181475939)) (lf 17114734785)) (node (node (lf 125906229469349) (lf 810733705034629148) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 806234503587856410) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 10335109146) (lf 132506789388489) (lf 132506789388489)) (lf 3457321))) (node (node (node (lf 145138219294724) (lf 3244399) (lf 145138219294724) (lf 145138219294724)) (node (lf 7449468971) (lf 9297933718055750565916) (lf 7449468971) (lf 7449468971)) (node (lf 16376307922) (lf 7674476113383164837896) (lf 16376307922) (lf 16376307922)) (node (lf 16175177937) (lf 1044956066809085994) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671562903) (lf 131954482839580) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 131954818482216) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520860) (lf 78074720927756) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816747) (lf 8781713142954398154832) (lf 17114816747) (lf 17114816747))) (node (node (lf 6375858207) (lf 1144021520621748288) (lf 6375858207) (lf 6375858207)) (node (lf 9298023808194401697964) (lf 1080990369707769956) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604255219359170596) (lf 693632410759413774) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 1135043461647171776)) (node (node (lf 11745435815) (lf 1134993977717522462) (lf 11745435815) (lf 11745435815)) (node (lf 12175328519692063621130) (lf 999889283538378788) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7315742763) (lf 130852219371546) (lf 7315742763) (lf 7315742763)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 1008898685709058088) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 2023466) (lf 1925315) (lf 1925315)) (node (lf 16040960235) (lf 8707755000186771390490) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342651529) (lf 3482023) (lf 11342651529) (lf 11342651529)) (node (lf 61026049810447) (lf 7084360458003596869660) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839151175) (lf 639585916695986184) (lf 5839151175) (lf 5839151175)) (node (lf 111830139851395718072385586) (lf 1071978764487606314) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165338640520) (lf 109964250300446) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622837) (lf 9150593959243499175976) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 8559928838321111941132) (lf 53332690001999) (lf 53332690001999)) (node (lf 9372081034554964132026) (lf 8781713150650979549278) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 126457260564582) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 9127223304) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132901) (lf 8707556835206096961550) (lf 130307766132901) (lf 130307766132901)) (lf 3547567))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 1008908581313708090) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 16577511494) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 990882084149346340) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537246853) (lf 3416479) (lf 10537246853) (lf 10537246853)) (node (lf 167130062749736) (lf 954873082634993692) (lf 167130062749736) (lf 167130062749736)) (node (lf 8120967253) (lf 90169080578056) (lf 8120967253) (lf 8120967253)) (node (lf 8121131109) (lf 114362497499206) (lf 8121131109) (lf 8121131109))) (node (node (lf 6862900449933387776138) (lf 878300894926897196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 1080966176693501996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862863) (lf 7674584201973245181964) (lf 140202833862863) (lf 140202833862863)) (lf 16980549821)) (node (node (lf 158336117375006) (lf 131955758227542) (lf 158336117375006) (lf 158336117375006)) (node (lf 17114325151) (lf 12013633548) (lf 17114325151) (lf 17114325151)) (node (lf 108203214755541699262988326) (lf 103363622961166) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244303))) (node (node (node (lf 303109) (lf 3277149) (lf 303109) (lf 303109)) (node (lf 33538124898341) (lf 1135023664531472468) (lf 33538124898341) (lf 33538124898341)) (node (lf 184724396580942) (lf 15838666860) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 8191291207615796346916) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9597722761) (lf 107212988153886) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424759972) (lf 6420241643651337650206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 8560136001704948105224) (lf 14832853147) (lf 14832853147)) (node (lf 991351) (lf 129757271130206) (lf 991351) (lf 991351))) (node (node (lf 237581) (lf 1035935128356700206) (lf 237581) (lf 237581)) (node (lf 35738221977629) (lf 1008916279371497518) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338129) (lf 108861046964236) (lf 6510338129) (lf 6510338129)) (lf 17114718399)) (node (node (lf 88253503491431971867082756) (lf 1117019164512288870) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 9529876494) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 8707800029585975410702) (lf 66527500754985) (lf 66527500754985)) (lf 3211553))) (node (node (node (lf 13355786375) (lf 3457383) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 6862945485923151052828) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1044949474772582480) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762365821102) (lf 936857579513495594) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 945853788618670227) (lf 136352529318008) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564823) (lf 8412499016312405999656) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 8191291192222633558024) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056315) (lf 8781650087062056714310) (lf 2056315) (lf 2056315))) (node (node (lf 120958896808090) (lf 1035935129162006586) (lf 120958896808090) (lf 120958896808090)) (node (lf 103916399599773) (lf 1080980471687053376) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 8707800028486463782924) (lf 15504007331) (lf 15504007331)) (lf 16980517057)) (node (node (lf 125906229436549) (lf 963856092365504540) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035209) (lf 1112503467505221658) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 103364428267546) (lf 136905372803273) (lf 136905372803273)) (lf 3326251)))) (node (node (node (node (lf 155655) (lf 3178813) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 783720903363379244) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173398139018) (lf 122057803939882) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 16846282987) (lf 8560226083593100328986) (lf 16846282987) (lf 16846282987))) (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 130854635823270) (lf 1080962877084827676) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976631495) (lf 8117206978352254140424) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007219) (lf 120958896275516) (lf 2007219) (lf 2007219))) (node (node (lf 101165338640520) (lf 878297596123529256) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416524441) (lf 1117024660258488360) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 6936669403027247153164) (lf 69825498701855) (lf 69825498701855)) (lf 68726792364093)) (node (node (lf 999903581552459926) (lf 139651400097918) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 1112497968739041288) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 90169483231246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227913))) (node (node (node (lf 1335435) (lf 3178833) (lf 1335435) (lf 1335435)) (node (lf 1044936279962452104) (lf 954868684320047168) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027448463) (lf 16577593424) (lf 14027448463) (lf 14027448463)) (node (lf 1135039063399416036) (lf 108862657576996) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 417811) (lf 1080980469271134236) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 8781388844198808289288) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 129755660517446) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 1026927928967725100) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 9298023798844391161900) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 9395585036) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664527069)) (node (node (lf 6644080675) (lf 131956428505099) (lf 6644080675) (lf 6644080675)) (node (lf 4362575929) (lf 1112510063635562508) (lf 4362575929) (lf 4362575929)) (node (lf 131407277777095) (lf 120955809267726) (lf 131407277777095) (lf 131407277777095)) (lf 3178773))) (node (node (node (lf 90169349832837) (lf 3211615) (lf 90169349832837) (lf 90169349832837)) (node (lf 59927477723179) (lf 1117010365533585494) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101206729) (lf 15972884590) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 12616957994) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9530605704) (lf 105563317952576) (lf 9530605704) (lf 9530605704)) (node (lf 466983) (lf 9371720695450234617886) (lf 466983) (lf 466983)) (node (lf 14698569883) (lf 120955406614536) (lf 14698569883) (lf 14698569883)) (node (lf 2040055) (lf 130857722298476) (lf 2040055) (lf 2040055))) (node (node (lf 6241361933) (lf 878304193998700596) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311901) (lf 1080981569990737966) (lf 68723839311901) (lf 68723839311901)) (node (lf 794705) (lf 127552744914956) (lf 794705) (lf 794705)) (lf 17114833145)) (node (node (lf 88255274414894044227608580) (lf 138554572824700) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736550504384708614) (lf 891790799531458574) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843598295080) (lf 8707863079980758712334) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3326241))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 129753983254668) (lf 6641602571436743295004) (lf 129753983254668) (lf 129753983254668)) (node (lf 696403) (lf 1071978769118249054) (lf 696403) (lf 696403)) (node (lf 16175194349) (lf 1062958370958917674) (lf 16175194349) (lf 16175194349))) (node (node (lf 1243039678521819140) (lf 878300893853155356) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 2023575) (lf 900822191330246696) (lf 2023575) (lf 2023575)) (node (lf 139103053766813) (lf 8560280116893024223240) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 8191345275000580702288) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 109964250579008) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 131956429357152) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430972003) (lf 8781641047976964751372) (lf 59930430972003) (lf 59930430972003)) (lf 16711950529)) (node (node (lf 8412526037914533249156) (lf 774706007527227422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839325832) (lf 846775147242684452) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579048063144) (lf 8781496940485470027802) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260721)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 1008900884732313644) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 12616958003) (lf 7449747535) (lf 7449747535)) (node (lf 1639378441399517284) (lf 8781641055673546145818) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 3154485289) (lf 8264979100320919928860) (lf 3154485289) (lf 3154485289)) (node (lf 1108007568553951430) (lf 84671522357256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056403) (lf 130854501072956) (lf 2056403) (lf 2056403))) (node (node (lf 85231410240267290920763402) (lf 963877533915988008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064422427) (lf 8486285994806401679404) (lf 33539064422427) (lf 33539064422427)) (node (lf 105785658228184424664186958) (lf 8117261023746805940236) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 14020088509751603462204)) (node (node (lf 4362330141) (lf 1035944475614822484) (lf 4362330141) (lf 4362330141)) (node (lf 12953575599) (lf 1044933528968298504) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611172) (lf 8707601871202370748430) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 123158725328992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 16577691740) (lf 16040845519) (lf 16040845519)) (node (lf 1135039063399366828) (lf 127554355527716) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9961593105863866925062) (lf 3473791) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466515) (lf 1080987066340999196) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 990866690986557448) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 127557308317776) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878299) (lf 131954482970668) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311931) (lf 9298113870836938735660) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 999876089398771724) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 69826438225983)) (node (node (lf 15235063971) (lf 1135030264486920288) (lf 15235063971) (lf 15235063971)) (node (lf 106115624304824) (lf 1062947927746248716) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143297191) (lf 130851414065166) (lf 131407143297191) (lf 131407143297191)) (lf 3326229))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 131956831617126) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 990900781685899334) (lf 1728595) (lf 1728595)) (node (lf 131407411994799) (lf 1071960072789655594) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13959807112) (lf 13423370392) (lf 13959807112) (lf 13959807112)) (node (lf 1564857) (lf 8265096195010743402526) (lf 1564857) (lf 1564857)) (node (lf 68725718605909) (lf 130851011411976) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039929) (lf 8707800060372300988486) (lf 2039929) (lf 2039929))) (node (node (lf 6241624093) (lf 1035935128759353396) (lf 6241624093) (lf 6241624093)) (node (lf 68723570745373) (lf 7084387492795500675124) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305041) (lf 8117459182130410602508) (lf 15101305041) (lf 15101305041)) (lf 17114800369)) (node (node (lf 125906229436579) (lf 756690509506084892) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 1044933529370951694) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404841) (lf 8781713106670514438158) (lf 132506789404841) (lf 132506789404841)) (lf 3309861))) (node (node (node (lf 145136138895364) (lf 3342701) (lf 145136138895364) (lf 145136138895364)) (node (lf 3154468903) (lf 7822194192156302082076) (lf 3154468903) (lf 3154468903)) (node (lf 7852499029) (lf 1112519965682810988) (lf 7852499029) (lf 7852499029)) (node (lf 16175194321) (lf 1062963868517138474) (lf 16175194321) (lf 16175194321))) (node (node (lf 1243039680132513796) (lf 1008913529384468508) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 3825639465) (lf 1080969474959999016) (lf 3825639465) (lf 3825639465)) (node (lf 139103053717661) (lf 8781650052977196253192) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 8707863116264642429008) (lf 16980599019) (lf 16980599019))) (node (node (lf 6375596055) (lf 131954483134528) (lf 6375596055) (lf 6375596055)) (node (lf 139100905971885) (lf 1080987070099095636) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971941) (lf 8707908114877520871436) (lf 59930430971941) (lf 59930430971941)) (lf 1144052860462039232)) (node (node (lf 3154452519) (lf 954849992622374942) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 891811143516471332) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 122056126218266) (lf 7449976939) (lf 7449976939)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 109962840965166) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181903) (lf 1044938479656304700) (lf 5302181903) (lf 5302181903)) (node (lf 132507057873125) (lf 8781713113267584204826) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1206980094170578948) (lf 3187075) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474180087848) (lf 7822284264148849655836) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798001593970114710) (lf 8191047997842755108872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 8560181066288524214332) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 1116999921246863400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124557991190806554) (lf 1080962878158569516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025195735) (lf 8781343810401557757964) (lf 123710025195735) (lf 123710025195735)) (lf 139105067180253)) (node (node (lf 158333969612828) (lf 1144030866671910996) (lf 158333969612828) (lf 158333969612828)) (node (lf 12819325087) (lf 98415686270988) (lf 12819325087) (lf 12819325087)) (node (lf 57731273252903) (lf 936826793187688462) (lf 57731273252903) (lf 57731273252903)) (lf 3293453))) (node (node (node (lf 73733) (lf 3227993) (lf 73733) (lf 73733)) (node (lf 3020251173) (lf 963886878691082324) (lf 3020251173) (lf 3020251173)) (node (lf 184724396580942) (lf 15570722920) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182222) (lf 8191246171619522560036) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11745222791) (lf 123158389325835) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 1117024659453181980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255135771) (lf 103363220307976) (lf 8255135771) (lf 8255135771)) (node (lf 16980549813) (lf 127558113624156) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241361947) (lf 878307492130979886) (lf 6241361947) (lf 6241361947)) (node (lf 33539064438813) (lf 1080962878292787246) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690051153) (lf 103363488743436) (lf 53332690051153) (lf 53332690051153)) (lf 14093884494345342271550)) (node (node (lf 29140078370853) (lf 1117018065000661092) (lf 29140078370853) (lf 29140078370853)) (node (lf 811075) (lf 1071933685114978316) (lf 811075) (lf 811075)) (node (lf 9076870067985174806694) (lf 8707754993589701623822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277083))) (node (node (node (lf 4764917767) (lf 3457381) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 8264852999531353325596) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 1062958375723958342) (lf 14698586323) (lf 14698586323)) (node (lf 140203773255855) (lf 14898937898) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 221203) (lf 123158389784672) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 900814494748737576) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 8560181037701221892104) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114409) (lf 8707854103567829532742) (lf 16712114409) (lf 16712114409))) (node (node (lf 121508719730843) (lf 1144021519816441908) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187765) (lf 9298023806540972556346) (lf 106115557187765) (lf 106115557187765)) (node (lf 106993846205060452603936802) (lf 8781541968785162420236) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 17114603713)) (node (node (lf 125905424130181) (lf 837755302798901276) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 98416625795098) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 936833390257455130) (lf 132506789388457) (lf 132506789388457)) (lf 3162411))) (node (node (node (lf 11342520455) (lf 3260783) (lf 11342520455) (lf 11342520455)) (node (lf 3154436111) (lf 7084333436405832597532) (lf 3154436111) (lf 3154436111)) (node (lf 134155184283858) (lf 8559919828922833928200) (lf 134155184283858) (lf 134155184283858)) (node (lf 16175145169) (lf 1062970465587003434) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429659287) (lf 1116999920441557020) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 1135017068535447592) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 7305550241306580729868) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816731) (lf 8560289170271767347292) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 116561655914580) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 1117024664285020260) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307766132963) (lf 6936669404126758780942) (lf 130307766132963) (lf 130307766132963)) (lf 3162371)) (node (node (lf 15503532199) (lf 774711505085366312) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 999897534573559844) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 7674737332057157451802) (lf 8255299691) (lf 8255299691)) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 15503515783) (lf 1026913084218572840) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 108863664209962) (lf 1925339) (lf 1925339)) (node (lf 15906726115) (lf 8781541976481743814682) (lf 15906726115) (lf 15906726115))) (node (node (lf 13490135177) (lf 3359091) (lf 13490135177) (lf 13490135177)) (node (lf 131403384938639) (lf 900818891990007836) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376054855) (lf 78074452492296) (lf 6376054855) (lf 6376054855)) (node (lf 2056437) (lf 1071986461069115434) (lf 2056437) (lf 2056437))) (node (node (lf 10268885128) (lf 774711497837576203) (lf 10268885128) (lf 10268885128)) (node (lf 12953526441) (lf 9371954888128416448552) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 8707502790911056789516) (lf 69825498701911) (lf 69825498701911)) (lf 2072701)) (node (node (lf 122608365592719) (lf 16107765955) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 12013600776) (lf 4362592287) (lf 4362592287)) (node (lf 134705812644005) (lf 8781343811501069385742) (lf 134705812644005) (lf 134705812644005)) (lf 3383707))) (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 828755251310133384) (lf 131953878827066) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027448519) (lf 13959299123) (lf 14027448519) (lf 14027448519)) (node (lf 139104396091621) (lf 1062939679261016100) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988677) (lf 3441021) (lf 11610988677) (lf 11610988677)) (node (lf 434227) (lf 131954818383900) (lf 434227) (lf 434227)) (node (lf 189122443133012) (lf 7674584199774221926408) (lf 189122443133012) (lf 189122443133012)) (node (lf 8121131061) (lf 120959567364166) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043492070650799079562) (lf 878304193461829676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004373065261210) (lf 9297996777246626889772) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202699612375) (lf 8191093036038052151308) (lf 140202699612375) (lf 140202699612375)) (lf 16980484317)) (node (node (lf 158336117375004) (lf 1117010368419266646) (lf 158336117375004) (lf 158336117375004)) (node (lf 1581121) (lf 9396215820) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118569510) (lf 7305757407988951777294) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3260687))) (node (node (node (lf 9463472261) (lf 3293533) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1144030863786229844) (lf 24741897609229) (lf 24741897609229)) (node (lf 22549364817) (lf 16577822828) (lf 22549364817) (lf 22549364817)) (node (lf 132507192090855) (lf 8781641061171104284708) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14026924173) (lf 107213927677996) (lf 14026924173) (lf 14026924173)) (node (lf 1098981675520925874) (lf 7084324430306089467934) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070931) (lf 8781496930589865377800) (lf 14967070931) (lf 14967070931)) (node (lf 1040503) (lf 130856782774366) (lf 1040503) (lf 1040503))) (node (node (lf 499741) (lf 131953073414190) (lf 499741) (lf 499741)) (node (lf 68723839311925) (lf 131954818531374) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 114358605185036) (lf 6510321745) (lf 6510321745)) (lf 17114587327)) (node (node (lf 88255274414894044227608610) (lf 1135033563021803622) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736550504854511682) (lf 12013649934) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500738601) (lf 8781587005880947834894) (lf 66527500738601) (lf 66527500738601)) (lf 3244321))) (node (node (node (lf 10134610055) (lf 3539303) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 900812294920142876) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 1062963873282097232) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762097385646) (lf 990900775847247914) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704687635) (lf 138551552573564) (lf 5704687635) (lf 5704687635)) (node (lf 2023615) (lf 8486285992607378423848) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 8707800026287440527368) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523849851) (lf 8707908146763358076998) (lf 8523849851) (lf 8523849851))) (node (node (lf 990895282651873420) (lf 131954483085370) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021037) (lf 1080987068756918336) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772442787) (lf 8781587004781436207116) (lf 15772442787) (lf 15772442787)) (lf 16980385985)) (node (node (lf 6641602578041397330052) (lf 1008892088639291420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557309112518) (lf 1071955127940530202) (lf 127557309112518) (lf 127557309112518)) (node (lf 132506789159081) (lf 7305757414586021543962) (lf 132506789159081) (lf 132506789159081)) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3195197) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 864785696656195628) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 127555362160682) (lf 1695823) (lf 1695823)) (node (lf 1126030764565946594) (lf 8707800036183045177370) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 122891) (lf 3539315) (lf 122891) (lf 122891)) (node (lf 130853629116558) (lf 9297969746852769595420) (lf 130853629116558) (lf 130853629116558)) (node (lf 122609976631447) (lf 8559928836122088685576) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056439) (lf 122058407919676) (lf 2056439) (lf 2056439))) (node (node (lf 12349284488) (lf 878300894658461736) (lf 12349284488) (lf 12349284488)) (node (lf 16711622825) (lf 1135039058768003112) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 84671790792716) (lf 69825364451415) (lf 69825364451415)) (lf 14020088513050675347548)) (node (node (lf 999903581552459918) (lf 963886881576763476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341871) (lf 936847137911209992) (lf 8523341871) (lf 8523341871)) (node (lf 1062977070778040484) (lf 7674584203072756809742) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3211601) (lf 1597579) (lf 1597579)) (node (lf 32438747488291) (lf 1008911879848591424) (lf 32438747488291) (lf 32438747488291)) (node (lf 14966972615) (lf 14764703795) (lf 14966972615) (lf 14966972615)) (node (lf 1080994218402152620) (lf 114360215797796) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482931) (lf 9371900838335818137628) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 9127149576) (lf 6376104027) (lf 6376104027)) (node (lf 7852564533) (lf 130855172161606) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 1035935128222482476) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 1008916279237279788) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 891789696731267084) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104127525053)) (node (node (lf 2886000675) (lf 131956428505155) (lf 2886000675) (lf 2886000675)) (node (lf 532541) (lf 1112511163147206668) (lf 532541) (lf 532541)) (node (lf 131407277777063) (lf 122055320911886) (lf 131407277777063) (lf 131407277777063)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3244383) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 131956428963936) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948553) (lf 16577839214) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 891816085010481194) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358739894408) (lf 107215269855296) (lf 114358739894408) (lf 114358739894408)) (node (lf 516135) (lf 1080959578684112926) (lf 516135) (lf 516135)) (node (lf 16846119067) (lf 122054918258696) (lf 16846119067) (lf 16846119067)) (node (lf 2089207) (lf 8117504250012521594950) (lf 2089207) (lf 2089207))) (node (node (lf 6241624093) (lf 878307492533633076) (lf 6241624093) (lf 6241624093)) (node (lf 33538661785629) (lf 8412724199592309817390) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212113) (lf 129751768203276) (lf 123710025212113) (lf 123710025212113)) (lf 17114833137)) (node (node (lf 125905424130211) (lf 1135043458626453624) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 1112497969141694478) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 8781650056275731136526) (lf 128108608659657) (lf 128108608659657)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961356) (lf 6862963500321660567580) (lf 129754989961356) (lf 129754989961356)) (node (lf 7852499029) (lf 1062977067421630568) (lf 7852499029) (lf 7852499029)) (node (lf 132507192107217) (lf 990906273405468714) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243039680132513810) (lf 878307490923020316) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 9076653869361316282518) (lf 8264979106917989695528) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 8781641045777941495816) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833435) (lf 8560280156475442823248) (lf 8523833435) (lf 8523833435))) (node (node (lf 2080595983) (lf 954870336271843392) (lf 2080595983) (lf 2080595983)) (node (lf 106115557073053) (lf 131956697792612) (lf 106115557073053) (lf 106115557073053)) (node (lf 57731139264549) (lf 8560289126291302236172) (lf 57731139264549) (lf 57731139264549)) (lf 16175079617)) (node (node (lf 8412526040113556504708) (lf 783713206781984798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309112456) (lf 11006271524) (lf 127557309112456) (lf 127557309112456)) (node (lf 8855486620552901755048) (lf 108861986488346) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 7046897705) (lf 131952939302956) (lf 7046897705) (lf 7046897705)) (node (lf 5436465167) (lf 12617932860) (lf 5436465167) (lf 5436465167)) (node (lf 1639370194860933164) (lf 8560289133987883630618) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1171595) (lf 3424633) (lf 1171595) (lf 1171595)) (node (lf 4362461229) (lf 1080966175619760156) (lf 4362461229) (lf 4362461229)) (node (lf 1108007568553951382) (lf 7305604282303086018568) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 7674737350748855124028) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 1026927928699289640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 67623924883483) (lf 1080959579623637036) (lf 67623924883483) (lf 67623924883483)) (node (lf 105784551419033653416149022) (lf 8191048000041778364428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980599021)) (node (node (lf 6509813789) (lf 131955624009812) (lf 6509813789) (lf 6509813789)) (node (lf 12953575583) (lf 1112516660436992008) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 8781388847497343172622) (lf 1892455) (lf 1892455)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 16107765912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14966972559) (lf 14898937907) (lf 14966972559) (lf 14966972559)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598986) (lf 3539327) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 6376087635) (lf 1044909887320309768) (lf 6376087635) (lf 6376087635)) (node (lf 16712114357) (lf 129756331606096) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361947) (lf 1116999921515298860) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504365) (lf 1080987067414741036) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 1044912086343565324) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14093884496544902529118)) (node (node (lf 15235080355) (lf 1035953271707844708) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 1062926485860220940) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 7674737325460087685134) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162395))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (node (lf 4094009357) (lf 136355549216888) (lf 4094009357) (lf 4094009357)) (node (lf 6107619411) (lf 1112510067527876678) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485231) (lf 13288128554) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13959790728) (lf 116561320018004) (lf 13959790728) (lf 13959790728)) (node (lf 1515687) (lf 1080987066475216926) (lf 1515687) (lf 1515687)) (node (lf 68725718605853) (lf 7674737322161552801800) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131113) (lf 8781587036667273412678) (lf 8121131113) (lf 8121131113))) (node (node (lf 51131384569869) (lf 131954483036212) (lf 51131384569869) (lf 51131384569869)) (node (lf 95507501207548606221221916) (lf 9297996781644673400884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123709958095056) (lf 8191246158425383026700) (lf 123709958095056) (lf 123709958095056)) (lf 17114800321)) (node (node (lf 99517413531813) (lf 774704908015599644) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 1062947927880466446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 90170288537626) (lf 136904835915977) (lf 136904835915977)) (lf 3326245))) (node (node (node (lf 1188972292462395396) (lf 3162479) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4228243499) (lf 8264916049926136627228) (lf 4228243499) (lf 4228243499)) (node (lf 134155184283858) (lf 76974940848136) (lf 134155184283858) (lf 134155184283858)) (node (lf 16175177961) (lf 1071971067906097194) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080563219) (lf 1035935127148740636) (lf 2080563219) (lf 2080563219)) (node (lf 8120639541) (lf 1008916278968844328) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520916) (lf 8781695088973470040072) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599003) (lf 8781650092559614853200) (lf 16980599003) (lf 16980599003))) (node (node (lf 4228112399) (lf 1116999922857476160) (lf 4228112399) (lf 4228112399)) (node (lf 139100905971869) (lf 9371954912317672259668) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328477483045) (lf 8781713105571002810380) (lf 64328477483045) (lf 64328477483045)) (lf 1144052859925168320)) (node (node (lf 6912548903) (lf 1008893188150919198) (lf 6912548903) (lf 6912548903)) (node (lf 647179) (lf 936847139790258212) (lf 647179) (lf 647179)) (node (lf 7315742819) (lf 127553684439066) (lf 7315742819) (lf 7315742819)) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 954858788715397166) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449862223) (lf 13288128563) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091627) (lf 11006197796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206988890263601156) (lf 3219847) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 167128854790184) (lf 8265006121918684200988) (lf 167128854790184) (lf 167128854790184)) (node (lf 6510272597) (lf 8559982879317617229832) (lf 6510272597) (lf 6510272597)) (node (lf 9224480056518695862450) (lf 8707755018878469062716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008792731) (lf 1135014319756378152) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 9297969755648862617644) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862875) (lf 738667307521572876) (lf 140202833862875) (lf 140202833862875)) (lf 139105067180221)) (node (node (lf 158336117096476) (lf 1008923977362178134) (lf 158336117096476) (lf 158336117096476)) (node (lf 17114325179) (lf 135799081615372) (lf 17114325179) (lf 17114325179)) (node (lf 61029808365639) (lf 990869989521440782) (lf 61029808365639) (lf 61029808365639)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3277145) (lf 2483101701) (lf 2483101701)) (node (lf 4094009387) (lf 1008922874964869204) (lf 4094009387) (lf 4094009387)) (node (lf 184724396580942) (lf 16577790056) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182190) (lf 8707755005684329529380) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11745353871) (lf 125357412614155) (lf 11745353871) (lf 11745353871)) (node (lf 103916265447589) (lf 1144046257217454108) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967087323) (lf 7305757404690416893960) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 129757136912476) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025421) (lf 109962840858670) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 7084387489496965791790) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 7305757406889440149516) (lf 6510338141) (lf 6510338141)) (lf 17114816751)) (node (node (lf 55528357437477) (lf 1135032463510175844) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 806234502782550030) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8781541969884674048014) (lf 1908841) (lf 1908841)) (lf 3293467))) (node (node (node (lf 9597689991) (lf 3359079) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 1080950782456741916) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916691) (lf 1071965574978715718) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017742) (lf 15570108458) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 679955) (lf 126456924668006) (lf 679955) (lf 679955)) (node (lf 1466535) (lf 1080958479843557416) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 8707754990291166740488) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641238713) (lf 8781641079862801956934) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719730829) (lf 878307492936286266) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187757) (lf 8265096210403906191418) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504023779) (lf 8117504218126684389388) (lf 15504023779) (lf 15504023779)) (lf 16980582625)) (node (node (lf 99517413499013) (lf 864776900563173404) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 12013748250) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 999883785980166170) (lf 136904835899593) (lf 136904835899593)) (lf 3195179))) (node (node (node (lf 13490004103) (lf 3285391) (lf 13490004103) (lf 13490004103)) (node (lf 4228243471) (lf 7822203199355556839452) (lf 4228243471) (lf 4228243471)) (node (lf 16376365269) (lf 8707493781512778776584) (lf 16376365269) (lf 16376365269)) (node (lf 1085498367919587536) (lf 1071977664975962154) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 8265096200508301541416) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 7674485122781442850828) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816699) (lf 8781650099156684619868) (lf 17114816699) (lf 17114816699))) (node (node (lf 87421577519247) (lf 117661167542358) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401632412) (lf 1117024664419237990) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108474425509) (lf 84671925010446) (lf 128108474425509) (lf 128108474425509)) (lf 3195139)) (node (node (lf 11745419427) (lf 783718704340123688) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 1062947929356861476) (lf 1794255) (lf 1794255)) (node (lf 7449960491) (lf 8117459189826991996954) (lf 7449960491) (lf 7449960491)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p34100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfdc1f9886d1f2222743db8119205b0c546975029913e210a773c3151ccd2c967208183205a403c0b690290e86061c20783f707ea0fcc81986191c0a0ebc09a83270fd2227c3dc8f92864f381415082a504e6086477386710cca18341938e6d062a2a5c0548b24a06705b4437889f0f8a40c61d7902f828e0672816c071205710ec06b5029882a0fd47758e070c320ebc09a902790de409644f87c5204715340d14e41882e10548078413081e0fd47208dbf1b7a36ec6d390110c3236e4438887f108a0fcc8114e41882a403c209840f07ea390474d8e9f1d42186480888711d3221fc42283f30a96407e0a484e4a0331b4c24c4e41882a403c209840f07ea0fcc80c80c51c82337c6708619203e3362720c4131c823fd4810c86f113e3ff64178feb8a9a111a720ce4107ea403c7fe86192042103c7f587430a66101c8124ffd9dba152c7fe5025875e103c1f9886f10e2227c43f87e9108a0a841528273043219943388edb2047152c8044feba01e0fd429c8ffd0c3221bc44f8fea9ffb3ff476e5021882a0fd41f98eeb1dbe186480fc54b029e3ba64388f5309c9390620a900f081e12fc1d7809707ea404c3a087431dd618644378871113e21fc3f4881105420a94139820b042208640618e411dd2006c0138029081a407c15b814706b5407e0f6857f0c1d407618a8234a03712fc2995019812e10ec20783af2002227c3f482a104e6405e061901580be035a800c3f510de18648004ce199b63384808c4bf0e864042809c4bf20231544299500fa0163a7c806c2431c9d402e12c823f1cd940260a784e4a00f00ec7f45005812e3a7c2078d5b2002227c3f482a1054a09cc10580c3004a006c013805f19be00ec108809f1c7e1e744298813200604bc0ab813f1dba3d8c702500386b60adc13781e6a003356c1fb87971fff052c0504ffd9d3e05541f984e51ff7211443f8833088d3fe63cf8ff7902a20dc2234ff587ea3b8c74d82590c313fce3cb886f07ea186466f8d5b1fe300ec04f4fef888e0a947f6cfc910693fae41784469fd30fd47ee4fe78da61b3c29b4fe58da61b3c2964fe385be1a6c2dc46df8dbe1a7a7f0c2b703d93f7e01d80769f2f04cc7cb8fc48f7b21fc3de47258e8614ca38dc71b0e4a1a7a7b0c2131ec13e464368873113a214c3db879d1f213f767ea809e9fb71c3412f81571fb3186479080a09faf0ad415980369fab3c8430c4fd38cfe3f4610c8afa9f9f214c43986189ebf00ec10c8f5e9f9b1c1c30c4fcb8ef6194c3ba4fc990a61fba7e3c837109210fc1f984e0805700ac00f80aa9f8b0234020814501393f0e0fb8f069f83152c2234fbf8082028c79086168ca3214c4394535861a0432298c53507fe14c2324c6510c9210327dec0ff092d0c3e187822a9f770abc18182c69f7322743c480749f6f06ac78f4fb580ea3ece3d0889d0f113ec604f8faf8f2e227c3c58074905320a41fd4fad887e3eae3cf8815106d3ea63cc80771eeb22443c648ad9eea22b246dc89f10dd233608081889187236c46188cc9f4f03ec084431b85520c6a7d2c2d905aa06227d1c0fb03123e8616a8108915f22bc4564f9f83da09b27cec0951f37025c0694f99897605f408b4f978f2a3e5644e87b71f27037408b4f91813a001408b4f8f8d6a3d927c6c1171f173c9c3ca4f8982023e1e22d84989f0b0ba40c44f83903622443d24f81909622744164805915e2012461c19911853dfe1d0828a9efb17547bdc1fd0b753de62be869e8ff30e8c33147858f0a1fe27bbc2af06da0bfc35e82c69eeb22bc44947db910a1f6a44bc899112d0b2e15782ca9ee7194c1474f718fb6221444d47f5855e0bfc163418f8fea22520c5c18b05ca063a7b7c19f1edb1e5c443c89f0f89219644288648f0f1e1c44386849ed7157c2dd47f5914a1fd23fdc7870ff60b4242fc8af10bd3da636082c886330ac436786ff0d3d0b1615782c485930abc164429185520c62147c28f05c60a4250cca19094a284a104c1b304113d9e43f87b29ecb116c23d4f63898a049a528c2b10df20ca2526c6d301fa116c24b486b8d9a1acc524432185620c822cac6d1040215942dc458f8b1e1a242ca410f821e0b6408347838d7e162a23fc78310d50f661df83d888f311e4345847e845b1d0c2a98665080e14b2114c22905ae08b2524c30f0dc528f651e8a43149a127c5284a3d947a29242508a3e947b128c2528a3c9ec3010c1298f5f813e3d7614f8f5b8f2e227c3f44f59812608ca7abc89d0fb93d563cd8f5390fe21127a8c03f042a01da3f1c7830fc53d3e302840c8fab214c3ea4f4d898e1a7a7a5c66f0c0a18ba7a4c89f0fbd3d1e02d8f45850202d27a1c0b51e473c8c3ef4f418996103278fc0431e3e027e046809e9e7f084479ec05500ed3cee2ff827b046502d604780b49e730c3c1134f37914a222240cc89d10313cd62fd86169e670b443f988af0ff53cc63ee889d0f293cbe02d80b49e5b024c05a83f504653cae3ca8f29913a1e82793c89d0f6d3c963dc8f23913e1e8a790c87310a61e7278fc1c90f321f4644887d09e3b15d430b4f1b886a199a78cc6d103fa0bba78bc39f0dfe0c9278ac4390185073e0e781dd006d3c4e18481089e230c240864f0f8d9e196c5bfc2050b792c365bf85c316193c360fe85b89e1702a41384f0981fa125a783c5590b45) (ReplayFast.packedGroup 6 0xa942b58273041634440f64bcf8f76354a3d9c415082e02bc383840f097e1ecc5e78e3f1b7d1ece20a80af0e0e1ecc0b681831c0f06142078f871c0d3e56767840c9f0f12fc2a8874309ee14b4773c6d31f0d3b3e306860b0d3d3a8613982a1204e401a703ce071d3f0ebc74dc13519c33e4c592c7b7113a1f0c0ce47b38f42403c0578707081e404420784150826031467084bf012a15441d784fb09ee04bc0ad84691c0e037401e80ed0f621ecc448887f0fd61e3c15082730186013c03a47a1815e2c943d08e979daa1c3476747a1815e2c9474b902f081e0fdc1f98417075e052c7fa879d0f2a1e5c429889d113e1fbc3db87c5054209cc6dc87a11b7a05b40c18de70a9637fc77381189b7b025c80b4db99b7a1c346dc4e979ab61c346aa4de7875e068a6a9c3f707e603746f3811a9a23009c0614b25a05e2c943d08d531da210846db80971a211e8681787a09cdb0bfc1da47a18826355c0a584171b76025c3d04b25a05e02bc38384bf164a354c7fa83af0f3a154442984fb0fde0a84139840f01a6035c04b805f1b36030a71fc5511c0b40443a184f71b4f3e242964b25815e10548178707081e034c06b805f164a12fc6ae85512022366c27d4b25875e025c0a3840f1649366e0c181609a23052c3d0c0d301ae017c20783f70f42354c76880a1075e1e743cb8853113e1fbc3e282a104e6030c0b68f948f43017c20783f708261e846ab4cfd99123b5c20f8ed0991310542098ee48f430ebc3d080a098f30a8413d8e64964b3fd43d0c79d0f2e214c44f87ef0f8a0a841398fff018502be0578e9f0f423a6480683f507e61864438887f108a152480f47a1964a02bc74b8c791b4e3a7c6888d3f07ea1e8444e886d201a18625e6c0dd01d51e862108e9b08463a8420783f70f4240440b68bcd016201440658cbe979b09e4727482b80661032407c67504671d0c33240af828e02ba117c6f9064503de1e1869e815f402c67e8c79164a0ebc1fa823320461864436886f10e2227444f887f0efa1f143f48811054a0d641ad82f5101e032c07b80af033903de1c582a903ea2f346cd8c89045e09ec07b8dbb084b150c0d340f787ee0fc42808425105622643ff82d100a6067407b803d0031203e6db82791cc908ce7f983af012a0fdc1fa82a10fd21f9c3f5889f113a224443787df101e1e843c6861906b20d6c6de8ed51c0a39b418982b70842032c1198ee319be001c00781a90356132c0588e3f02da012c09480a903ce082c0394ff3875e0fd47f990230c3221bc438889f10fe1f144088359062a366c0b7819c9fe70fd41508ff320061fa280ec31506b133f60a3902f18f20ebc80e889f0fd20a841fb83f52046186443988530f3a028467e82791a5d408e6de82791cd940761fb83f510de1e5c30c80a11ab5401e3db8f92a00b227c4075003913e39b44378618a0030c241da4ff3862a3fcc1ac87dd113a20327f9c3f707ea40727f4cf5710d93f6608c83151cc938ee01e80749a23096c0208fe898f32c9463c903d028e2c9463c8d111c7605b406383af20760fd47688ed50c3221bc44f87c51f2b150c0d14e3b875e2c9463c80c72076410404b840f07ea3b5430c886f10e240dc44f887f1bfa1fa440882a1054a0d6c1ac82730416084415b8313018638ec012801b004e049405481e698f32c9463c8e9f1a7e3a5c12d9007019232fa63cc147164a40bc7ca83af18f205b406490231fe53e561fb83f51daa3f646a94c79a05e025c20783f52002227c3f482a1054a09cc061801b004e017c7ca820b205e0fdc438887310fe214c408879d014231e410890031a453e5630c90049a232c946888f95207940fe09a8dfc9f2b051c6888b251f2a40f60638e969f2b344459283f5207640fc0b68183075e3e5481c8e049f2b2c9481d83f5207a0fdc1f98f9510d940fe5928d1120760ebc81f503b84b240ea81fcb25081e0fd481f903d012e21bc438889f10fe1fa440882a106b209cc18980c3018e00946fe84cb0259410606280c719ad40fe1fa9037207b186481dc0c71da940de438887f10220d6418a80c71cc934466888147028a34fa688c3f707ea344474f8d3f04b63f62688c3f5205e0ebc688816d206e356c81cc619204621ba81bd02f075e0fdc050902d8f2e408e44f8fcf8f8a0672688d02f075e025c20783f5200240b444f87e9054209cc06180251f9e34446ad84cb025a1864189887106b221fc4084fcf881e025c8179001113e1fa415082730186017c1fb83f50142408c3ce8fcf19bd40be12c82571ab540b604b840f07ee0fd4800889f0fd20ebc15082730186017c8168c791fb2337a816c3f52046356c30c887110fe20448168358a047401c8024e41902a1e7a592c3f5082e403c7208b251b7a369c30c8147075e21bc44f87c51fff05b48114ff587ee3ffa6f3c3151cd12c96720816d201e104c5928e9b1d3e060c6f383f50c3221b444e87b702623e4e1fb83f31f252c9659284131fea0ebc437889f0f8a39040b6902e9f2319c439f8664964b2c947c8502590fe1f227c8d00f1c8205b40c18f91206e04d48125037818a325a81ac7e9054140961fa90250c32031466f50338fba409e44e87e6a04b0ebc8134f91875e39040b6900f1f22052c09a8d109f230fdc1fa8f911a223f647024f9187ee0fd47c886191ab6028481287969f23)) (q (ReplayFast.packedGroup 6 0x21fc3f48811108a0d645e984e50a720ebc3a18533080e354c18a8c9905420a9413982190cca19c47064d5399660a841528273043219943388e7297a7382418a8e6e90e70964208840f1bfa19c46cd8eee8e4b2d9c057841908220fdc1fa87251dda35847ed8ef48e4b2d9c057841d08220fdc1fa872519fe37047ed8dc48e4b02bc20883af081e354c057841116ce0fd412c872502da060c5e9870d0c3221b4439889d10a61edc3ce8edc97a7357c5e98e088e4b02bc2088b6704b23e241d7826f0e4a05ac538876f14f11c96208841b1ace103c6de826f051209647c483af1f0e059c26587249f13052c0a78d5e9f0f29c41da830913ad359e1fb83f51de63f6c6b34ee58a720682672cf871b012d9e0578b671dca051c2a88539075e1064208841d1b8603146728055034e1f2443f878f1c753b9629c8551083a1064208840f1ac23bd46e1825b02960ebc772879d0f2e214c44f87ef0f8a0a840d1827302da36f27c3c3151b393bae11f8e749daf0d6408c880d9e4e203276ac3151ce9381620d84111f2638426b2ceeb1655354e6b282571fea1e7442987ef054209cc6de816d03062f4c7074b67815e106c20e84190822103c5b38ef51b8a3bec80883af02da060c70781351aa61c1c7c987b7113a39d4406823f20392f4e09a83af04ae40b47fa4b67815e106c20e84190822103c1fa82591c0a18644368871113a21fc3db88111dae02545b38bd317a2370c6e384bf20220ebc0b681471f260d646c0831302b604ac27d803301c61c8c7ca4b6787ea096430c887110fe2044437889f0fd21f1420c841116ce051c1d7840f06b20d6c15b8ea1075e02540628ce505420a94139820b0422030c72280250036009c0f380a91ec639c418a8e0a96cf0fd412c861910de227c3e2841b0822103c76a8b67202205b48184e9b875e06725b3c3af081e2d9c0b681831d3638425b3d0130e9e1d4c5b38ad11656065c775c0a915413b5e1fa82591c0a186443988530f3a02bc20e84111dca3b5c7fa8cfe9dcb10642088ff51ac13b5e057825907ea381430c887310a61e7476b886d113a1edc208840f07ee0fcc808816d03063fd4689813502320c546984edd9fea344c09a8f929daf106c2088ff51acd3816057841b083a1064208840f0e0e381438380af1daa104420c8eb29dab103c6a9841b08223ae2702cbd31b86371c25f8e049d4305b40ce4dfd8e8637f273bc3151ced3a7e43f878e9d2f11c42704e6582e238fe2a1819e9c0f00f40764e01a05220ba6ffc86f113e20ba6fec7770ee20c2c1da8187051214cc20386649b7f09cc1504da78902129a057c0af1d11354e80881851f0d1ece07687af8f161e3644f87ae80f70ebc03d44998fd6041e448878d0a0902be75680af020e1c347534107820e12643d98da70aaa032c6a98ea90cea0ebc2a18b67149e36e678883091b6f0b941da4da78f66031c0834d9b875e086403dc03d00f60a9466fc78d11221faa3d9c4990f66337a6a9cd530842107c6df4d539b76108c7724cdf9d5210846d447b3820e126481787b304de19d4064810f142d335e07d8f1098f31e6c81281a68f673abc20f8ea88933041c05784990e0e153c25f84f7081e1ecc80887430a5a2f3e3698f88959b1edc44e87ad01d92b263bb877106160ed2563c67308a51ece6d484231d5d1ec644887b08f4301046a24499820e031c24c450b8432141601e807a893302bc38381070a9e12fc27d8d9b015e041c2a78707097e13dc207852f0a66103c25f8fe720221d1c24c432385620c8a24cc45b012e12641748067051a030a193c67d08a5041e05787070f420c9c76a8e9704b21ecc76884211b6e33f438383f707ea0ebc083816d0a0a05fc0ad84c509f614e40629041034a1f143e587c9113e214c43f87df0fde1e3c15282191da619c4732850b068208dc003800f00e9142e4f48f11154114160b683af207e33846fe449d8f6e22743e141079da210846db8cfd012a103c0628107081e3b442108db7075e314c04a83f707e640fc6fe8171179e030c033849d0a72379c3e2889f0f723f6224ec50b015213ec52e84c10a0a127452d450b958e2b24565850b0eb62b325e7cea11bf91ece25f855109ee1ecc2a884bf18a6103c6db84231dae40443a18da68f67154425f84fb075e13dc23487b302b637f406e812f018a335c01e80ed0f6222443f58c788f67154425f84fb02b6103c76b901102da381a193c0af08261ecc1938ed90e1a3b8a193c0af082e1ecc6dc8415201e1e842078bcf02da061c0c18d531dba3bac1d7854b029e1d0c6f380c50f96337c42987ef064d354e3868dff026a15347fb4bcf815e1ecc5e78edd075e152c0a78d531f812f3e20a840f0e1a3b7c3a183af179e37fc2658533028e38fa5e7c3af082a3b7c3a1840f026a38fc2998531098e315c24c854d05b20b9407e83b5145d1ece3d0900f082602bc38387b31dc62f3c0b68e9f1c02056c26284fb0a723fcc801c1471bcd3fde6f38ff39fee1f325e7c413082e36ec67e8095081e03145e78e01020f056c2628127004a00cc07080c3081a041c325814713d12f3e2098417179e36ea71fc5391c7b111c6a9c1a71a2320dc66dc8150f992f3e09a840f018a336c1d7809507ee0fd41f980dd007a2f3c44887b101d60adc19d82b9023638f43db804b113a21b43f386170542) (q (ReplayFast.packedGroup 6 0x203a43fc0911f3121de3648fc290d31b0c23d4231812608c211bc093046d21763648f068b4b1b242d245a78d92169a2d1c6c90b4508e60498238846b024c11a46db81263cea18ec2a90639122e365848a8d8b1b1436d473b8d8e1cea39ec6c70e791cde36387368e731b1c39c411d8122047208ac0910229046e048811a8233024408c43c787720f1a1e6c3b907990f2e1dc83ca822f024408b40b7811e02da15ec2a7057902c604780b08173023c05c40b3811e02ca1e4c3b907910276046809c8143023405040a3811a028a117c2b1045d209667e84111911205e21a90109017205c4054815913220923fec8990ff91f9640a87e48faf20543eb47c1902a1f023dac8150f691eae40a87aa88b3227c22c43fb913e0fea00cc89f00311f3e44f87ce90b7221442e4359914a0d6242bc8a51145214e452885a900f2294403455d90a61572409c853102520fe43f883e8f0322443c0484b912221a241ec8911079206e448881a8fff22743ff477d913a1df241cc89d10ed209e44e884a8d0b223c342482591161a12411c88d0d09157642b855c88b320e422c43fb904a0fea400c82707f51ffe41183fa85a3200416847fd8ffe0b423bfc7fd05a100663bf80188f031e0400c477d8efa0062797c099012e062a78bc41d011e3cba78ac6d11ef53c363688f7c9e13118c7de4efb8da23daa77cc0991ec529263668a4882530264094412581320492095c099025504b604c812c87bb0efc1ee43d5877e0f5277bc0971e29030e04b80c286570ac4195432985620ca23a5c6cf0e95049e04c812688cf0f0423340ab812a02aa371c6cd0dc5039615a80e4858f0abc16345bb8da216ea5bfc6d116fd16f636885bc8b6f1b442db4ef58da23c322dcc6d10b710f6e1df83da87af0efc1eb4569878615a20dcc2b3037121ae3698f08892b1b4c24a44978da6125a24dc6d309351a463488fe28bc31784435485190fe2142779c08d027203747c680a29de310c42064e9b89863a6a440c85311013bbe04685fb049e3efa774c0611dd13bae2cb85ee9dd3018c1774ee58bea190a3c9c8150f251e7e3cf8815106e110276ec70d09c93b5e02a8fde9dab15240d341f185a21a1479b87fc83d3088c177402183e200840f44e9f82fe0bba74dc4c10d3d39de007807299fb33f420c841b1ded39d6767865e9ca71f8c3df480385a2205c40147b9913e1ee23e4c1a70a0a3a7c3e44887860e0ed2421c8871085383e2728de99086227c3e281a69a83012411281f09a1b37a468681371a8137a6099814d1bd134ae12d8d2a9c1b1e2c3cbc89f0f2d38160ec82289bfb0f042064dbf80aa38ea6cdc25b0482394a6b3c03b081d359602a80749a57090c6954d5385623c5a673c4bf09f13396386861897a700ec10c809f16cf3d6c1524a2788e203b2491c2d5051923367ad82a091131d1414486648fe30e5c3f88190864b0ac41ce832490e7052c09a814f1a2921be48589290532248a3dbc3f507e61c343db4863a03214c2408c2b106491fc616c83b48fdf14b41d088cc8fbf40940ce47dd84320a923e6c3af05410fde44c8862815f20543f8407b815e01ec1fb47b79dd21862392c4711425103e10c8f3c87ef104474543f19f721f721acc8890d0901ee057841908223acc3928b67015e107420883591de237140a783af1dd601ec0b681831c1e0fc476a83f707e63b5a1f8c0af08220d6420e8dc516ce1c9403d81831c1e05b477583af1de2053c3838ed50822106c77d841d1b8a103c1fb83f3023203143db8ce7113a1f7c3e1821903463be429c86711bf901ee208841d1b8a3bac778814f018a339c40884cb00aa0ebc208841b1df6103c1f887430a6614dc29c8481034e01ec3e587cd0432214c40a8ef90fde208433882a1079a09cc2cb8f1a902310447078ed5075e053c208841b1df61d0c707840f083a37140628ce718ce025440880c300ce1f7c10c8ef90ce219946b2860d1e220ca451347df88220fdc1fa83f3054a1fa444f87b90fbe046c00982371ce920461fb83f504e60a8473a87e91e9208d21acc72516ce02bc20e841107ea09641d7835902da20446e0870d029e40e2408c3590822060c4088845826a053c704481186b2060c0b6825908220fd440888450c3221bc44f87c51d3521c664c8315196521161d78259081e0fdc1f987070e1a38245e981190f6e22743f387c3108a3bbc3388ee51bf921161528219018a338a408c259083610441fa8ef30e1a1864436889d0f6e38121acc3af04b2106c20e8411081e0fd41f9814710e637046e3870d0c3221c443f8811108a0d6427285390e8614cc2658ce490e70ebc12c8095083610441fa8d530996359c439861910de21c444f887f0fd220441ac8313025a00946df8f1490e7104420d8095081e03146a984cb1ace0ebc12c83f507e21c344398ce30a721d0c02a853700f612040d3820b04321f143e68eef113e2054338886f1042359430b83cd0eda15ac2cb85ec9acf0ebc12c840f07ea3bcc386861910de21c444f887f0fd22044150835904e60c4c06180250259354e20780c5075e096420d841107ea0fcc6b38d530822106c6b38165018a0ebc12c870d19c601ec10c8eef0ce235946dc89e890e70314208870d19c61c1c4394d67875e09641fa8ef31c221c3430c887110fe204473b83589aa718644378871113e) (ReplayFast.packedGroup 6 0x1c1c318518f835e07e47ac47f78c0a18b23edc7db0fed463625f914ca317101c3175189898a13e28c3c7270ef546162a89042a307427441751818a9a00f48bbd17700e945fe7208fc6a2fb00ec8bdc14d013945e601e84110a9a35948bbd159087d45d61899173898a04aa821c435208540ee81d8788a2e31b342f650878c6a18bc37a9086a2df101c316516d8d32183a8b5c16d102d03c67f080f0a2d320bc21f4019835600628b3c7ab106d45963ff882ca2bf09248af516382de02ca8b0c54b087d457e2fd85750c2e45543ebc7d710e94576416843ca2b700fc850888d22b31e4c41b4fb7848e3eda8abc72709ed45560d581c8a2a7206c41851519f5602728a7ce0109d1453621b852ea297185c6ff888ca29320d422051478c2e3c8404f5145911a3eac04f5143896a0fea834c03d20d13df62208f7d105d45060ca82a0a27f0a7c05b913d9e521f9a89dcfc9054944e62a884faa26f09e47948f571e8a44d60079114a2673ca4891513189960642897c6050cc9447e360911ea25b39dc0e4512b84e608d2869c27321a544a601f8f42a0f3106c83c5127801a01ca892c21113f920062fd82430c2e194440048298f2620a2891c05b083a02ca868c78721a144863d590aea23f0784162511d8bf60fea88dc7430cbd44661478a7ea22f0a0405b51158bf6090c7ac511384f244462fd8f58a14704ac8518126a21f004c7ac4f4588463d12886c2f70d89442e1428f16a2130ba41465105a20a03b2883c4fb09f21aec37a869ea20b003403a510381ba43327dacfb51f2944062628191073a04aa87fc8570e2143f602d8fbd10421eac77950bb82f214fc85d50fb890243e63a18536a1ef015401e8fbd208a01d287ac03d1e8543ce46d90e2a1e3408c85787ab109143be0b78423016e190444087a89f2701447c950ed807a014403a878b0f121ee47948f92a1d7014485e50e980e60adc10581e6a1cf08042b281b8a1cb040424d50e38bea185a807c4b5219a14fc793900e909f107c3ff484d826612ec0b88517109a213c3dc881b022e00341e450e187360c8a86fc2410db5437601880d903da0adc07550db850e0a241774185830a061c17750d988c640627a1cd6500aa10642438f42a1af103409587010645435625f84f6a1a705b4061509f8076427c6b250d191421c42867c1d5006d202e18d880b0d0943360b890cb8976045a864c5ff1eb1431e033806905dd3ef620d8fbc9d3f060474f50c5896a05bc08b849d033d3ebe0288faea07312d40b79039022d430e01381ec9e6317ec12782371e620282860ce0d1ac942fe79180b6a12f0efc84b50bd82f2150c85dd0af2173067c85bd0250f4d42d63c48f29215d42ce03782eea15f10848574f9382de3e4c05950b181ba03b2857c179016542b61ce8322a15702b406950a980b610740b7813301663cac04e50a781b204b2852c6051e8302647a050a3873a08ba850c2151e79427e3c5909d8f2e3f12644c4311911426e13c81ab1e5917be2d685eea133099402580aaa12f181477850959ece1e6a849c5b107b54246129809ea11f121c845508d884205f405b508b8836166c1e350898c12421e303869e89cf18c42068707095a139a842c6c10595420e0f381eb0b120b1a840c7270c6141fe1e582730b2e198a83ec48707913fd62ff81ab1fe941ee74d869f0c12103283cc5ff07f53e6630284310cd63e6283bcfb300e5419e2109066a0d700c40f54ed7a0d63b5a83ac305058d41ce1e58f831e2d37f6266869e8e3b1cb438e8e9b1bfa1a7a838c39b045d41be8358d66a0db383404e506b9c1a3fc2834cf7500e9419e0be80b2a0cb1e5c051487b8c8221e443d8f4910361b6c00783caa0c71c8434f50618e4e18b244fc79d0f2a1f8c794889ea0bf003c05a505d808606ac0518f310db5416e82887a30f2e028282cc21100f140c681880b4a0af1d2c3bb50558f2a028a829c77b0ef21bcc3a5439f873e1bfc3a54f798b063de2828c2791e2d0b4643282d0a09f09cc14f4107820e1e62826c45b092d402e211900aa0971814335862ea09312d408d5023895e408a823ce41013920461cd8810903b145c428881ca08b20643c450438e8614b2820c0dd207f04f408b503d8e060c9281dcf29016540e63de87a7016540de06e8116817302e4818cf231eb140be0d58f58a05b1a642c950278b5a0f52811c53b09c13d0621a8f40a03f019401b501d8ad6072280bc27920221e8c05a50119e92023c2fd827907f6005c7ac4f438f1220641e44f3b84f23d0c79d500f90821382806c73b102a22ca805c0511e89401e203865e8aff06d42bf4ff786b221827fac2851eb13fce219806b04e6030a7f3c1b3006d3f8e40588b69fbf18641fc84e49fb3054c0504fc3896a3efe06e811a9f7b166c1e5481f9102207a7dcc48711493e662d686629f2f12ec4474f9580a202ca7c8c25b1fe13e3612d8f7a9f1310c41eb457f8afe16a42b44f87886601ac0614f7d8f2e3dee020809e9ed7027c7b1c00101693cee2fd8f3784f208d2783c6ff073e0c8a779c2811e2d34ae0be887f19fb00340594ce18bea0a043214c898b5a0f62452c05b0791228e79480b4913f02d40078f58913b02447cb489982623382448c08d1f7d223e0208ef2911b1044220488b84b234aa116c4350459222621c8888910b18347c8480f886a)))) (q (q (ReplayFast.packedGroup 6 0x12c0638eb7257a05b43ee8ebf0a964b1441b8cdb24f24acc74992b184c202aa3eed2bd02da4ad402592c9015639841308e93075e08ec919819d0f963f243ee92b0a59304bc0af815b1d2637e41d780dd033a1f143dc8115062a398295ec0c71d6e4ad402592c91d7e4b34055812f02be3a4c1d792bd1c794b360638eb70152098491992cd0a8a3b1421b84bf20261d3c27d52cd9d260ebc52e8a9f0eca13ec25f84c51d8a05c46fc52c9818e4ad496288351f924b2411d826125623a4c73083af0fbb09ec3ee8ecd0ce23b22965c3af034d4b2606392c510623dd441b8cdb256a012c055812f1d6e152c03885051daa0a6c963c10f14294b167e08eb6a58705240cf51ab8bfe46aa95ace37007e08440638eb7256a4a1475652b5818e3adc95a8e37042201c4219806b07b24b0c2a68af7146a07f41868226a5873adc29c9248a58300fc6b2528580aa4a1295fc2e9044d4ad695a844f257b153475b5285a50a223295dc09b01ad4ae613c8e60a56b38dc22792b51d6d4ade11e8e60a56b084492452b3825e067a958c23b04c21f3474952af8192031475b92ad9a9e460e2a69182a55706e401b5297a52e02d2954c05b1f794a9e06e878d01d54a9623884a69c0338042724fb580a23ed2951c12f026205246fc8ebf00563be2950c405006d460e8c18446a53f20f4418529d80ae05cc059529b8a823b1294cce611a9e092c74952978f5222043214027804e16541ec50a1807e428294ac5ff1cc14a4e20d83caa5231904947c7e511054a362cb859b1d5a4a2e21383e1251301941ec455f8abe16da836d06d00e5215642a87ab01654a1e03c87af01d54a168ac8076a50741a4418504582b237e40b790409e7b015479e90451f794a067ae80a0a4ff353c93ec2411cc12a262438a88a4f70c540a1811a816305bc0d187c50f861ee479480b701620fcc0068116a4f3053c6f3527780d6322293ac141022d49ce13c80b4a4e316242c0869ea4df165c3988644888b14f4222526d882a104c763526b87de109c1f6526983ee16962ac85a4965b05e45965267887201ac2d983d890571054221431f8132133c18f882a914b107445252658482027a931c8b30e7549862c28265209541fe02d8f29103241fc05a525f83d600840da82c30d3d49761d782a4a2433ee402d9121104140fe25a903e9dbb053c29f84af1db9496e0a580a2a4b3090c2fd9257888647766ff8616914b2064794805b114a02cc24091dca4ab463c42e461f880e187c27e43cb80aa0f2a929c071021e28da928c101092d493e2c28634a08f13948238848a49b154c33d8452a4971534924d231088d491e1088504a48b1ca431a5243897e15448ab51d7a3ae028239bc6e70e6d424e0379092a16701b485952418082027491fcfab111946260ad91888a6b021429a523d830604b291dc23f1cc148e60878a3c952b021c0874a8b952a2a7c1978a8aa46f02a413752359f5a0272778c3bf1de1276e15c89daa467051c7495231a2b21412917c06b08660f5a813c431204d48b607e9018905720ac095522b80e2043a914c051082e45da861c01b21853ec601d8fb0a44f0f2c8a98440a15b04ac8568126a44b00c40f652238902488620e88a4a43f054404e52079b1a36cc2ba8db0a077057c0554b19892e28f2031c1b3080610240248063006d0d261a4834f067a2d52538cb19163629b41978a7096372c64199833916352cb6028903b00ed2c9e06e8041240e046a590c5ad0cc60a2c035849707b92c665378b19068a2c8258fd21f165a2c7c1978b26a43f487c590833b1635487e19a83471631487612c8e889003024c400521b882e02d290ccbbf00a22e0a90bc03f17e148561098b08a42720b422052118aea3532695cf271e521084695520f8f7a20ca906c66d23451f463e887baa41715f474d520980b64692903c7bd0f36028a902c6d10d9e19a2901c6c30591480639186bf09fd47fe02880b0a3fb1b9c8d3871310ae22c2342c7850d0947ee20b80b695f315d457c51f98a8211162098444a3ef105c22051f58432084c65551f3880e19b4316510d8d4e4432455c78511552aee2e28abaa3e3201445051ef8da21b3c32f51ed80da0f628f5c2a100f647a67e491489e4b0a8489e8f1690ff3c9443f4ee99dd2022a5b7cafb16de171c5b951e7885619d422951e588e247628f1c5f5082a1ffa8f0c82f22c145968b28442a3bf096c30c51dd82da14ba8edccfd022d47660a991b923af3d5427051d5905e11028e9c4e123a33d4c4198442a39f12bc20983faa23b024c88e51cd8a7213fa8e5c05b079547261d0828ca1db04c487650ef850243ba8e3c13304b602828e2c0a31c82220a7eacfd50145410625a9040a38711c481151c18f3a1ea404f8001016546fe2fd8236a37b096c04f51bb887e20bc3cb91b9808245ea8dbc05507913e4e09880dd01da1eb47948f271f2546d6308826c949317a452451b3899604a20ffc0371fae07fc17746f58dea1bdc20651b1862204328d7c38f0e7146b62e0885ca35709ec11a51a987c601946445147808615d48a351a78dce1ce221ec413087a3e0428a51a5882e11048b380b4a347181431851a18cf2114a8cfc4bf086a10328cec04304ba027a8cdc415088146662ba8f1e9e371d0c78d51979f7a46568a9888ca2a305348a89160a3270e943a551918be6) (ReplayFast.packedGroup 6 0x1b4c784532d8bfe08da995c53909f54ca61df840ca64f131477853258aaa4682991c72f26254c862578516a63f05b40964f819f02146298ec6c10b151fe63fc865ea1234244986c79726194c6e33d8630a633011c0555317905a4582156c2ad054e03aa98ac41107954c4e262815d09f94c4600687c50f1a03b2987c543090e106428b4faba2c23eac7ec530d905e47da985c54d033d4c2621383d6a41f47e49079102a3c310bc2065135905a3ca44178f4904f244d493948a3882e47842a58f49082e090c13c8443222220b400788a2a60f22cc8d7530580a242ba981c4af09c94c0625b92ff8f0e228438940f7878203da563c42b158d42d602890b500e9440e0989102a20b099431947939f8e1e4c3da9104a5fb153410c9248a5f7004403b50b1826242c2973c03f04224a12706d02911b64b9c2704d678076359c70691bc80f31e3c03c52f9877212bc20c87fea5ef1cc432f52f580aa41f2834d0690f314746270841323a145fe01e9104a07b151c8dc815308e245fa091c12320794bce108823d00a200fc84d8076a5e309e420b8441234a20bc977c00f1e92445242ac179084214fc2578854a5db105c8b0509b8f123ca43c58f4921353cb613c8f2ca5d7051487552c580a24b147a252e9895e213a973c3f90c2d41c61b390709fc710bc21a85b68ccf0e3437882911fc61ce2330c667080219820c7d295031e44327f3c3bf00de3f9a83ec41920f94b960a981511981197632b865d08193436376871290e721cc68652a38d4a171c94dc2fd0d894a5e1cd828aa52b1a9c15e528d85fe49f635e82c4a4eb1bb418d521f8dce1cea877c39b0655437e1cd8664a17f05f4480507f9eae3c9c11a823107f2004c08d506d884642fc7fa505b88464a5a7c5c4b524ea3e2c05050458de21cea7b5c03b00a241b2182c6b70609016602b80590ff9230e79788c2860b0c143714f5b883a41fa7a3c1ab038938f636187f49b4f1cbc3184c41849e028a5a2c24120b51f761df83c124591cf61508f5b0145112e39e87dd19a619d4064828f0e7a19d476687dd19a603246d982811c7a19f4764928d08963ab47a387a911024b9a225c73d089e112c3ee8cd300ca0f5c1ec83bf0cea3b340648db3050238f40658d4f08a219f4764928d1886311c5a285430a923b1475f848d097e4a5487786411bf221e444180990f2e1eac20680b50ac60004883921f02ba3a4a5a2c73d089e1f7466986751d9a03246d9828108a22d12410c8210f56311245bc2a51eb6028242ac8550a2d1cf675b9045116e353c39e927d1b661104417882d0f2e3ca495c8f6a916f49f46d98eb7208a310486f8da702da22da6d3ceb7208a310493e8db30e7a369c3d48f291cc23f24416827905424a8c94d8442a5a702dc957d13d05414a8e25f83af1d261cac2a8815f09f549f63ee92af19a549be7f682a0a08b1f746698417255e36ca620cebf1d6e1cf43ee8cd322c220bc41687971e523f646a78c41155e369e95c80b69883437c39e8eb70a96458441787970f7231046fc816d0fba334c0628db302f23b142658435106220f423887431b4e14da622d0511cc131063ee8cd3026e02846a7904102de2abe0628db28e7b1f74669873d1b6649f4969473da5723adc20b90df0e7a1f9c7e48f29106a02dc0b691611d7e22de40b81791d891cf693e8d4f1d6e105c45b8ebf22c220b479480b500ae016439e48b78fba334c93e8d4f008e08ec972473d8fba334c023926f1d6e105c11d90df0c6e3114620923b20763afc8b0882f105a1ee47949045016e05b40bc81771d8a200c9518743116e11e439e8471155d4b9681d923ba4763a4a937d26f1d92085c1d882a2a4df19c486fceb70fba334c766867f082a437c03292af07c636cc140926f1d7e45844178835105a220479492e51d8a10bc1ec859725cf4a5432042f9853e0be415052e59e8a00440479295239d49be3ee8cd307c61f7466992af1b660a0403284150a9a110c41a882d11023ca405b816d02f23b14217901324de0f62971c2510f994b860af8f94a5bf056c05550df9d6e3b3475690df1b664b7620a805b050202d496dcf29105a223286fc7dd19a6437c969c0c51a9d437e86f92d2a59f06ac36d52cd8086424286fcf490f2e4b3c00390df1cc11f7696687dd25b301c406b52d3905e466a966d2d31cc209ec96652d38cfa3b2410c92d30fba353c93e829e9f8712fc2148fc2a5af466c76652d58f323dd428552d38fd21e5c3ee8d4f00764b3e9328e609f87153c29947dd8fba36cc02892cf1f854b46128925ca59f1f746d980510cea3b3480587a51eea00f403982190cfa3b22966c6751d9941de028907720154b26805828125613f0e75b84171f861f746d98eb7082e484e7949212a58b41a43d24899827605bc1d78898a57b09e493992b1a27a0a7a7cac04b2561226644c819d216e3e5295ac279053d3f0e9398e609c7b108c20b8ecd0cea3ada3eec7dd1c7a37e23eed2b5025e1f7429c815b02b23afc74983af034e409441980c7258938f695a812f0fba14e406380a91d6e3f0c74983af1c793f0e097815f1d7e12d4962803d01ba20bc41b90290f1a1ee466d84e501d63f0c0d38707056e0c4c1d3837aa56b1f7429c92bd256a09840638e931d6e0ebc223883719b648cc0d352bd8156012c95a52b3875e053c76a47dda56a)) (q (ReplayFast.packedGroup 6 0x2e765cf8b9d05dd44861e184050c6244843174c758c6218d4303859098e731cc63a82eea8db121c1e3546b8e5e5082a34c523092d519e3959420a8cb17d444854638d12183a5fcc4c502c12dce0a68bf896e32dcc5b885c515f540fe34c85908233045408c801307f208da67ec16f19fa40fa1b0c36102594c2603283e126114ca6071847a963b0ae458e526ba4d64ca41f654618236004c11b545f86264cb2a2ec40709f9516e20a8dce9dd715ac7754ce78a9e339aa2cc3e307ad515e38b869ea8ab1cbc319545382f2448a188c31102114f9e2cb93e6a8a30e64332544f873a0642a26c39d024d512e1888fa6a89305149205447855e0acc0f354458aaa1ddaa21c12b01c61a7aa20c21522a950fe1ef943d884e0c9a2d7c8190f2901a603485aea8770c548df8013022950e6268840c97d3502c4408be7906a466a5cbcbe717d20bba5cacb97172a0bbaa1bd0b309260f72a1ac1511d1517be1ef85ee998712bc66154339e923d62a18c3cf147950be36686cf0ef1227e44f809ea85b37f4096505f813e1e743ca87e31e52417c888542b8f4a206c7dc507f845e3c1c3bb5055862a04fc83f905482170b5c08554298aaa479aa13c06b07ad509651b84511469508e36386c90c795086262815d09f515760d8855c864f1554193541fa6a6315a86ac54f21a9507615b81e6827304e49a49054a83749a48e5863ea733150c9cc5419893e067a078c013035203c2981c53f26054d8e3959362861f07ec18754178e564c4a974d2e92601505625b87fea827086479e45fd8bfa12e43ff54118b8e2ae2a07c1332199503635c85929ebb3d748de540b882a5002713c2530482389aa04c00f22214d2620f9348a80f04f4076540584de2cc2a01c6530cb617b2a00c5f50c81457620a915ca7ff47e48a9907c8dbf0bbc0f486df0bd94ff641891f8a7f737fc30d53f9872a0a325e6c13505722f327f0c1a91fc14d1e2fa92e89dbb1c34421449d826a4d1c24e93969bd314fc76e814f1bd12c960b88b2522054fde0a380eca7eb173c1ee53f38bea106c3ff53f18bea106c1fd53ef9f924ee29f6c48712fd4fae243849512fd4fa61d793728fdb40943f64fcd82b613140558fcd09f94f9e1398660a7cb11e40878a328e031c0419453e382e212ec28c53e187ba16b41f753df826a4d1e18a9346a7b312fc9ec53dd81ce07129edc3af1fe71f347f981a49f9b08ec7e653d98aa213e273bce7703894f5e12c925ca7ab06d42b453d38dc217b29e8c5fb04861862427c093109d4f3e1d793b8a79b09ec9b753cb841607b29e4d38d24f14f1e18a813515214f1609a81a6a27312fc89c53c3817e19829e0c5ad07b94efe12c870d277b17d430c4f1b8ce23c6a9ddc55109ed3f7e12c870d029e3f7a9dcc27b047e0a829dbd2a3276b219444d534b81224d2a9d9c35910c221da9d8c4af261d4ebe1d7813503394eb61b981eca2130b948844397872e0dbc1da492385ae248a9d5c347031d4ea607080369ee33dc410d53a7855e0acc0f653a58b364d929d1c44127433fb414f539f855e0acc346869b0b1607b29cec2e905ae04229cdc23f24b91dfe110821d05dd09d613a82770efd4e66243937081f703ec17747cd84b21f329cbc17127114e563988ee4a72717ec124902ea72304040c6439b87360a329b7c23f26dd4d962ff9364a71f20d47f5538d85423fce0b68ff2a71700c40f35389826a379a0c3c187270f0a247c3535388664d4a9c2c6511e694e0e78480369e6b090c79a5037826240da9bec4b526f9210e0d3884309d14e0613d8642a25b1f547ba912ca6ff004c079537d826e13829bdc02502b602ec77c537981f6038477c4e9f8512061c77b42099d3e02fc1045377812212d48b091e3105907a610f81e8a6eb056c26284fca6e7051c0d345af8b5e0822566d10302620374566537182e212ec28b536f875e04d418a82a120fe1f9a9b6c3af062a2cfa999c26126654dae0ad9369898a04a29a4c09126914d9e2c3869ea6cb09ec320536382ba13fa9b0c397076947768ee91f8a6bf025c02f80491fad4d7602f806b07d9433e0f290cea0d7007c835535b855e0acc0f7535996fe0f7c2dc4141896a05042725357804a04b29aac4070c614d4e36886d300d60f7230fc6350c3e18ca9a8c6d107b943260d590c8a69f0534811534d8c5a101c27b534b88264d2625d87fe909f12bc2ff884ea68f12ec0b88118a68b0abc1588380a6870ad4158812a8f3f1e7c04f53418cca1cc428c533f8d7e11ea6fec4cf1bf94cf64178444a6771af4163533987de0f6299bc023006a079a99ac43701854cce15f8020a663100431952958d0e1a4c2c851718da245c2946c8391059448635c8590a07304dc81c50c5826e4312426c41910993cee1218f3aa023090c808509b847a426a836c28520d93e2e0a08f8a965b10748904b1b88422cb21a4c3491635451e2089160964f04e4593507984ba451a82ec09320f1403e09b900e9fb7090482e42f7811a3f6a156c03d0559063e17b818ea4f712d493d4fb9883a3ee292dc03b24b53e4e01e8f928abb0ef42ae445987761162116c6750459487e17b9294a3970e2490f5045883a472a1c6c38d208949a62e19268a49b10a492651b181fa46c243bc5c310ed38f61b58e3c86db0db494652038606480a997c0fd1dcd15fe305857e9e13) (q (ReplayFast.packedGroup 6 0x2ca4332874303192ca680a8ef6928f241c49e8909165102064a3894b01ae034c02f8fd701022882594c0a1259a04bc5b9826329a5259e49e872905be0b74146866d120e24f448482b1055e259c05092cd025e04cc1c0826316e652c45ed496792ce0b7c49e82dd051a181413989090d361a3415882af0f3a3f2415083a706f6098c2c8862c95b3316c1098bf492cf0b7c49e82dd051a181414584391212013c56c8c311b4e098c4b38ba517e252646104ad98a960b7c16e828d0c0a0a2c21c8909009e2e944b38fd918421e5c208916892cf0b7c16e869d05c2259a560c46b102927565ec8279182524f660b804f127a09a416e82d3076a10ec55189d501a52a8e027902a93ab0ebc15982b1055e01249af894f12be0cec4bc862b03da02244b6493d927a305a4b3c5ad22362c8249ec43b009e242416e82d3076a0ebc7cd892901ae52dc59449098efa241e0278ba48efb0904601418984c616146a0411392ae0cbc4b3404f809e531c0898c07031203145e041898822016c90982b1056a42bc05994cb1685044e02780c5298e06240899131268a30845e38bdf1862104402d94b28227062416f82dd009e044c062828b05a60ed44838279177e2f0c132823f075e1df2483c095120e2fb41d7893d296e2d02483c047012a0acc157826503ce01f404489411fad06260278113018a531c02382dd05a6241c0c483b512120b7c16e828b056231745e58c1b082e09e489a936d22c22f84a5f8c5492130acc1578411299a2f5c5e18441105e20d446d8fc91e6a4f5c2b593ca920f2fd45ff94d7177d0626023869b0d1a0acc157826103de079c112858a8227013c0c481128efb02545948929296d062611e94c705be0b741708c21018a2f1c145827929763c5c3d48fc90efa44c4133818915891df616e82d3055e0ed460b83af053a2cec0e08aa28227013ca638c43184217ec2088113018a2f1a089c23d035609e4a5d805b0171013ea67804f01522752027c43b01aa533c04a82b3056a4494a6c8037017a02ec5f894cf012a0acc15a94d9006e013c0358b87242e0b4c16f8227042201dc3c587891eea1f3c4188bdd047a2b64560809505660ad4a6894d9006e01ac21d82d305be533c1138add07d6241c1588adb1212013c16e82e10356455413d877d0ad6044c8258b9718be4dec8a38b92a9b30b4c16f94cf044e2e1ca6c8bf1047a300aa6cc90b04222fc2a6ac3af125144960529124a9a70ac4157872907014496a6789d585c20b4c08282df044e2fc45c38211224a30c44ea94bf02622f7aa68c2d305be533c11382e118862fc45c38255042204144fe54cf812a10ec02594cf1fae534406a54cfa99e00a4a6a94d2a9af105c89a888ca9ab100c16e82d3076a02a49a18bdf182e04d41d788eea9a7025402582b3056a00dc16f82d3055e07bc0f3822b0bba178c4c354cf8096025416f82d305660abc15a826103de079c11585dd0bc6533c4c38036a99f012c15782b304c2079c0f782df05a608ac2c2856b25c2533aa68c06b184245e45c354cf887603540358c21188630c460184110a96496252cc0a914b144c60ac9130a50b3c8c9c9514988224e148a45125829227525c9c2e105a604148928b92a27b105ca594bdda50a301a517c03d04324a120cbca2f032e277a53ec0a914f92d0e93980b302de2f7259fd13d0f992a8e15882af16222cfc5a18b3b015218ac19c8aa2a99b09e490454c7812a531aa65c16d025a132c60641cb835601140e554c3a986532641692eca98f011c80f54c582624c2aa61cf291e4e33f2898c2dd05c20ac415a812522624d0a986d30d1f8944ce8998794a9770ac415a816d02de05e45ef94bb1871403e238900ea38705248e154c1808248d280fc2b3056a0efc80f54bf82b652c2a5ec41100aa4a0c8b054bb899604b2551caa306762a42a5cc15d296152de03f80831fad52d613380aaa967037481c54b1898a4d0a9a2c15f0e5e099c9a25427815205aa955c06b08660efc04b942707b23c242d892aaa95f160c83d4cc3842a1412660ccc319814d260999348a70701ac21983bf012e0fbca1380272705002e005801123c552b63e1819ea6933c9c9a48015219952a638d94a8a9570c5472c54a98ef61ddc370874705dd529e3838fdca2db1a548b654a58ac616e2a51c6c10d3d52860a48d48a93f043c4eb42c18582161c010549d82da0cbc0ce549b8ca220d48b05499808645127aacf5509d1482e2c1920aa92f093c657533d906a11128e7d1cf267952560c180c29f6301547d8514d8996060c8a654939ea620cc8b054918e4e4d32a47ce3b22b2466a9ddc7270c694d5e25f93ba97f32fe427f4f9782e23e5a853c31302da429a92dc1ab272646fc139831326ae030a834d06924b53cf601f82151e7952360aa870d09d1522e37d860ea9131af41655487800241f292bc2490bf615d492b548582a63f645cfcb9f0f35520e243851aa90305b47cb547f8af251de2b892fea7fb4ff484754738b8217140e452918bfe4a4486453fd90364ff212ec25d28e6348212ec25d28ed2ae655c8a6b03822a32a3ec925038224b2a3dc045028e0ae4075547981fa126aa3bc2491a5951d60e0818ea8e7093c70f41cb8572072aa38c041008a3482a37cdff21c550ee12491549097172442588309ca70934a1d41159ca604525cfcf532385) (ReplayFast.packedGroup 6 0x9eca7fc017222953f60bc9116869f075c1a745618ac200daa7dc66f08a5366e33b8d9a9e9f025c21c8f4ea29f152c8a79160a8af1a9c88690ffa1fe225273bc03f0fd21fac3e78f751ced366e6cd90890e42160c31a4d9b8c5e18c42c1857d28ad073601f8072838f073400381c699db33b46cd8ca899db084c1088ceca8831a6434984d0a87300fca204b7b8d0e1a4c2c94567806a06e434c86930ace50e21e9c3bf07a52c2e0bc816f1c2d2c265bd8b090b822c2a5bdc5c70b8a2dea1e9c4270819040e784803707a6040c24d410d80e20432a1dc2e305aa089a3e0c7c110e91f5ea1d87d71e6953e63e08848a987105ca6154f78cca197c10285baa2bb478c8ae54f580763d0aa79c05b217953c68be87990f623dd40a2847122fd53be2388a3ea9db51bc415479382921e4aa75c1791c7d4eae2a78b578852114a54cc6bb1ec90a261448ef6951f117c22e812a95073dd43d8917e86371bb438891f106350d562e381c127550d3e180927c867b0cf419b8351069e2a6219ec33d15060d545ab433d867e0cf45474b5586a20cfc5aa54e9885a114aa73c33106960d0c5ab54e5a15e459c8fc4ca3994652c61088d9b843238d2651ccc50426328a10fc2571b3501a610f80688bdf19cc2f7532781324c9a566c03d15994d661029358a0bb0ee482e4ce188463382967c23d259d2f862c08be08583088c160455d8c02157286cc101296103fe07f90d898cf013c6334b2188622c828f5c43b23d5538e30891eaa64b0f9499250d78132435a953c147254d4a1e01e9286a4bf4e9c92f50dd803e4372883c407220d405e1219016a3af15248eb4faf9f5e45f274bc5471d2d53860978792a45300f42a39228a9bf10448608ef2a0e7016c3a184350cca197c139859720e53ee620b8fb8a9bb14ec95254db8842023c79487ff002242baa6cc5f5083e19029f9c3b927e53cb600080071e5933f64178cfd1059535e01f9058a95f15f4a574be1836a16cc5f054d3815a03528bbc54b007a45daa68c2430db6001c6b254cf8422492aa65c281234945de20891768f2700f43c954bf84ca18baa5dc255039152e63fc828aa3bf17d48ef54b787be2b1a88bc423222d1f7e3ef87a680db01b407083d702023be2a58c5232099389e12d8e26a553010c04f4f839f06488240fd2a9103e52662cd85f5083619029d6d3ad03d548469088d20a8c311c46a453b38d3a40629b6c2e10d3a125a9a2cd4500b633ea958d2b1016942ee0a490ba973f46e40a98b9e8cab195410294a4a1e34d3c0a690f110920004720917aa68712bc2a091e4a66b053c9655317875e4b4a7dcc541087e454c7dc51d18a7a12bc8e8523f886a1d0c3345217862646aa909c7971f19417e12d827920bd47861f08452a32b00040a4800d144d45a60b591b2a263132c04c83bf23c13c8e7918238a24b099c81d47938a9611c43c950c19e524c5a67ec7b91e5233f283ccfc9054140ce3f382a0a02b1ad43714fff830614ca7cac54b22c220bc81488db1fbd35061338c6d8e524832635c55323cd31a62a491e498ab00ec86091bc9837409476a4c0d882a4582605c03b01452ff60ac8f948acb017c99a4201840215942dd4bf582de448a40ec421090e207491047db857a1f6c10d4bed8d9215649d94a91889e18c2538c69d0d1a11da1a4ca7106922a44541833115092a461a1833715212f86303856882170ba40854bcf897e410c5e788168a4b3d148b384468a3f149428f840c97bb1c9c9064bdb88c603fc07247e584823f623e0c7c10fca51825e1c04f18512f063028e62972f465498a4b9380d610cc1ec4b4185be0b4c59d8b410b0a08aa3cfd19b105e1e7c7a48b73800e1b6a5a1c43504652d0615982af04ca426405281ee96770acc157804b04ca079a58bc13b14c92b668cd916720152a8e1208c0e93ab18148cf496781ba0062483c6db04f60206819829e809f02046218b41009e2a8c5f8935f077e308491f8b411546013c5f8935f0806241c12d80a1238e04bc9a18bde809f013c21d80d7120e4b343cb882f12ce300c2fd9079187a46a44468c2092cf241c5a092cd0f2e20bc8fc8c3912ce017c21b80c303062f7c0998c4b1fb6300a4b3c907259a1e743f182732726300a4a3c243173924f65da82411821242621d80d28103013c21d808101a50dee4ea827b05022f02040c097128e1e5c417879d1f922cec49e8909009e10ec15882af0e52020433b8691111a259c150829f074e0dec1318ad9077e01ac2198fd707b2020c06b496792ce251c3cb882f16762d0a4b3c9470f2e20bc040893d0e5247e43cd90250f3a3f2459d890905620abc4b3812f16e60dec1d3875b05422c5c21b8fff20252dce4a38797105e020444691f90f3a1f8c59d893d1212098c3108b7318da30345fe8b1721912dce04b8437097e10341df8c20962f31b413d8c0c92cf0ac4157837d22720e9c6368c0d04f60a824a3c907127a242405092cd128e04bc09994b929a6098c5ed40819676259c027843b0f2e20bc0408b1716872d0c8b0841518952d0e635827b18152c5e484893d12ce1ca43ce8b3b0fc61e5c41791f9162e1a3434e84bf0aa211ec27b4b1798da303413d90c9162e098c5fe4b3b92ce24f4027843b0c0a19b45a08b29167652e40c189470f2e20bc8fc8fc118d12d0621d804f01a52cee16e82e10872))))) (q (q (q (ReplayFast.packedGroup 6 0x10325d8c46124e12e76a7090988b6b0254023810280df01bc2da83d8973309ec9484b958cee4202040c081259d2e0e2fd824d19c92dce1208b7324c92e061f7922e962b18142ab8233886a19b41194387854e0e1c7998ae681f70e8407d4ae78d5a0d1c15e46b78d6e41d2572c00701452a8e21391e089e313c423b44ef89de11da4a3c0dd218924f614286ef8086091c44f469b896a47922eec2b1056a132c91e42b381ba501a146c6ef051a177402782b3047a303c33c8c088567177402782b30dde38d433c8bf68bbb0acc14685dd04aa090c5f545dd85660a345728bfe85670a3457382b31682013c2ee86791756090460445dd8dde0a345518bb085670a34159809b12790ace573869b051a08ec16f82dd05a60acc17082af162a17744a381ee962b0a3411d82df05ba0b4c15982e1055e079c4a3c04b128e2ed234dc28d04760b7c169822b0d352b9e146823b0092511c11286ef051a013c5518c6501962ec2377c28d0efa1bba49ec25b12791bbe2df82df05ba0b4c17086ef15ce2c545ce8b81009e30225c0c28d04760b7c16980cb04561a6c5f54b15962a090c1464b15851a08ec16f82d318ce2ffc5da869b019608aa573c67b17851bbe146804f0dde08f460446ef8cf60a343778ae5847a3042377c25505191a6e34d868d055e162c010458d80d610cc99c437b97ce4ef2146cbc30cf60a343778c5d0b1a2ed45e1837b0192427c5cc46ef978619f41bd8bc32a521a442278b928bab14fc990428d8b1a0dec5e1952905be0b7416982e1051a032422785d517762e7413d867d17020b7c169822b183a2ec22eac37b1786113ca9480c90cfa1a445c98b870baa317c6b38c708bab30f401d94131ebe09ec603458d9786031c1bdc2df05ba54a45e182d305c20dec62d8bc3172a1bbc5c1928b15ce43f4610437baa522f0c2ea8b950dde2e0c9458ae706f6163406586110b7e1a6c346858b184254cc2cd8bd48b1b0b7c16e82930b1a54cc2b580cb17763cb4609458d8c2216fc34d868d0b1a3004109857515c92b9e5e18b9517064a2c37785d505be0b74a94829317960deca948bd90b362b9c58a8213177e54cc2b5862917ae5264879887897072f0c5c18bc70cf62f5a5e3cb83172a1bbc16f82dd2a522f0c16982e1178e0864028926318b719ec6394bc797062f0c33d8b9897072e54377952917062f1c62d8b8698df17d430b886d10ea3ca47208f450002027a62dc21900a2498c5dd837b1ebd2e0e5ca86ef0b7e54a430885d505be0b74149869b0d1a2e0c2c59522983b08645704b838b7e54a45c18bc7183a15d4600921924c53076a9486110b7e1a3434d858d17060dec5724bd5aa52312c14084230bea190443c879725522e925cad529178619f434846ef8baa2f0ca9482df05ba0b4c17086ef0cfa19ec6388bd5172a31bc14084232016014495887a30f522e0c3cb88db1f920a847f88bb12a46012c2b58c0f288e186c79d8261066a3072377cbc325161bbca95952918e22f5462d8e35181e4b3c3f187a91de51bbe5e185d5009254cca2386290cfa4e7a2ead5291786082ca9582d305be08ac2ea928b0dde312aa95c67d1785498e140842325611bbe5e3952b184117562ea869080b30224115400b882a17d44368839284621d40578f29050233847a280b705420be41c4800b0a2201643779262aa6b10542fa94231e520a046708f45016e0a8417c86e70712002c288805924c554ce02493a6aa631564a97c86110a615ea5f3c65117cd47c614891f10e2554b60dd826aaa57016c20e8281256139de1a98e76aa5319d45e152a9a5522fc2796cf3510da21d47948f571c823cb48de55278fd254967a4902e970752c416f82dd05a60b845ca82131705548e02593a6aa432f4413c8c08a50b09e49429050aa3f05146a7551b8486096c6965517878610142c885930cee546a867c3c109f611f2205c1e503aa1b0415790cf0816545ca8ec70501ed31d663a858eaa3718c42c95519a8ba369aa50c14529414a860a292a0a57f1bf47a652a19a1e04f46a4421d8092087284acdb1226a397a68fc2551a3d2ce60209094966b39dc1524b33885e0faa26fd2bf09be2cd459c44df89be13745994d1f8486347a59ac4db1669102e20592a0aa2f10242018036aa2b131426080e4aa1b011c81d421d843a543284ac1532372425407a4b67a4ca09045b34d0d86823432a89c087089e035a450c8a11a1954462a28eb0aa1f543c0a781351be5543e74681371bc941561259054820b021c082550d836607aa7f3c40309f13c4674681531a792df636686cf0ee12c362c285f096130c541258a6e95773f9c2dc4ab7957a2aec5354ab38a6214247474ab1810e3c42530c9cb0b8e246a52ecb09161a2df252dc4df09ba2642286c3930645142652d85091562144c55b45098a1a14245594a5b94ba296c2838a60a5330f3c80c488b91164a6295fca7714f6136453a51c983f6472229ac30d0a6a021495f5407807a11c4a035153911a454c910550b826252b60b78d2b2959542679387c31c7d3ebe01d8fae903b05e429f84af1039541e329828caa0b183420654c188225302a6ec3f323c9529e3278f86a8df51bc8cd531182f242f49888e3ea2fb529c86a40ff81fe049a41fc83f29b931e68be814d18f144d620b91350885540e05994c99e525322a80cf49223a) (ReplayFast.packedGroup 6 0x10747994e538f723d247295193862a0462898c087118d442e251897e8a3f100c28f50ad9ef218b27f1d0d31bcd3dae35e81ec85370a6c4c3896b8bc6246a198c33112520cdc4a7433186620cbc492433f92d624944ad833f129925ae7b5892706a225aa7b5c337067624e2788d3b710ed34ce04388e2982725fc3ee88d4932326444cc898f87820efc25188d7245a263a5fbc6b90b152ec647284a111b1077e21b8097099254120e8c1d103be00da5d6c06528b12e865968d549613442c6994ab78132131484b46f7896a04f474b465988e2151c2534623a59e34da28fc033024e0d9409644e788f2119a224c47b21a90ad609190ac83cb106402d81790166077685b8de682af2fdc4174123856a038c93840cf892e44c480c401d80961c9c394816b02461d840678fe30e521c9c0ee804b0c4e00743688bad1742055455b401d82461d8431192db019e479c00e8023273e11242068bb1089a1c5c938845d152a28f2091c6270c56188c39392db019e479c00e8023273e1124206844d0e520794025942f0dee05a452883491a79033e2c2804925b6055c32c80cf1fc61ca4393851f03ba012c0118039003a1604311862b0c4e4afc0b580d7013a11343cd8f5309ce11a40918761156e464c1e7923882471c9c025872902d6007431180230b0a012496d81570cb210347f1851f03ca006c3158627161244bc0618123069232f47268e95048209ec7af4b09a5b6012c02480d7089a1c9c394816b257e007431180230b0a055c32c840d0e2e147c0f2862b017e43841a48c1717622aca0abcb09019e3f8c3948727009600e4609815725aa0272609cf111b4a08647b54b09819e1ca439380490e0e2e1c5c592e523721e6c7a9939f18264c0c66740cf8e524b6c39380490096008c00e85850c4618ac6188c351d1a05440678659081a1bdc5288e5b02d22c246f940cf8e4e36b40248ccd186a30c496d804b0046007431180cf089243b420686f71be53f8e39385851d7a4ea401c85850e0e054c9e58ec3095e3f8a9e5c585273e30f461f8c12a753012c6a9c5851a99304e011801d0c46354a37bc6f71825464e8c985b6a73f4b6c024858507dd4b6e313872700961ca496d5339825e21cc26690a2a5b705ac55392bf828e3c428f3c04b1749464e2159053a0be3bec32f4d53976a10a437a9270966730fc9384aa99a5236d2275c4eb09e6428a32cc42d08660faa28fc5850c56189c28f804926722e1a28fc51f0de61b3c0f2804903ba012c0118039003a16042c286230c561ae431392710cb22aa459984ad099a1c1c39487270ea605a44398d5306923a3c7468d3d1fc714fc8234b33881a3bc421583ea95531bcc367804b003e1d348c9874b073e1ca43938753285a4b6c0b4887306921d1e55b8e908cb31b3c95f8bb51666103228fc6f30d9e07940ee804b003e16042c2862b0d72189c28f87290e4e1d443a9874d0cb2414c8c9839f05ba4b6ca168b7102d20d2474846598ea2479c5e1851f0de61b3c0f281dd0b021614311862b0d72189c32c92708a3f1d0c31181dd0b02161435c86270e8e1d345b8851e8e8f1b3c011801d0d223f8c95f840c8a3f1d1c3a987270e52188c011801d0a3e16143138e9120fe0794025862b02d60d2232cc6f30d9e012c00f81bb0cb21d348c9874b073e1ca43938753285a4b6c0b4887316e22aa232cc0490096008c00e939f0e521c9c3a9874d2752196420684cd02d24eee4398aa6a75306ec5b893a90cba13340b48d5310e62aa65548349031e2a1a9d4c663087203429cfc42b0ea253ea99cc07116822e9416f807105a608ac6018c3d0482086456f4bb18da61bdc5d845618786158296dc2e30e8a16e2103c065040e16ea80bc421095e405a7aec25b24c60a040008f5ca53f1044253929f087d4aa61ca90009fff002c9de4061813201849d4483b899610dc7ff47858f0a20ea93ac10128d149462fd8c089a1b04dc686434f86ea0d3a91ec6a50d8948660de818ea3c30bfc1b483b4a37b12fc27d50b3a1660f72863d0c7018503a607488c8a32336ac22590f39cb23a949428e2ea18b44d46ed4a69842229a23edc149026237ca357c6af03821f6a512c1450262343a511ca250946288a102c6d1040a0bba840c5db07cd41d67d29360a0bf197c1028664a06308042dd83c3006d33f620b8cfd08853fe6302866b0cbd3eb633d862e9ee719dc9dd4f3b8cee1c5c31648b7875e052c45b4f3384b609e482f85fb000e00048184f2d8852109c7544e2784a608f46964d2984f20a047314d1f9a3e389c69c823d1a5129b619d8a6c9a3f389c68f4f2b8c0a10e48f780f71d363d3a6b3c79d259933960d493ca98e73fe49664c71906a111a637cfad2599319e33591a280233ca42fa87ff00223d121eac6d30da20f52632c679084e0f7c2294c5fa37a3cac7a24c5d8e5219dc31a419185b20b540c84c5b8e5e5462204c4c108120ffca574c1d897e15445e784f6982713349384c1185fe0c1c0f64c0f8e2e1c8407b4a9f875e152c54f4c09aa4e0a7a5ccc23d1731301e108803f20ed300617182d5045514a6294925097ff105ca814bf7a0520fec8c884e497d7132c0934be7886a3a3a5ecc25b18dd2f5e28c82730e6219925eac06507c6022a403c80724e92f2e230852709a12f1e96d9122977f10a42064bbb817e3dca5dac429098e)) (q (ReplayFast.packedGroup 6 0x397a45dc0350046082ca588261263607aa1a6c503130e0efc06b867d0cf63aac6688d4d18aa112a1a5c5030876035cab28545130e22ec4c087630ed21d643b7898b131226344b686a30dce0e2417d86c5112622bc39c890f06960d3449580a911e1243e35182fb0d8a225442b83b7219e1c4c257915c904b052c12f80a08a0743fc4c383bf1176209433e867b08a219d40648eab1d86112c4c08ecb1b6217d402d945305021e8c82d8503121d209687f956b27d60f041df84952aca4fb41e083bf092a25fc4c38671104a1104ab1882caacb261c2a689810ec61da43ac9564aac7261c33b844b11760edcab187630ed21d643b7898b131226344b686a30a1e0e241d791e323f94fae87f83c1077e3acc9f58ea4aad743fc269956d1d6614fcab5556d89a6152cab5c557130155a65548f16aacf152c4bbd1351cc5237614c89768eab1d544c348c587820efc78a922d11ba231287fc98721fe1d563aa875911a943fe280898721fe1d8c3b495658ede26344c5898912da22b635188ac91bb23740cc88cea7db4fb475555638a822602ab0cdf70ce237ea7f3c40309f611f47f35553aaa625d223ec3c10d7611f438c80f6aabf07b44a78e2caabb02242f483ecaab71d0480c82e101ed554e14c894a929b113c4a648ad85f61b1445691caaa332304471547587824cfaa06d20904f239e291bc40309f611e28d7c36f246d3c561e083bf0a56125271ec4031c7a13eca9d4db786de509a460c44d1181296e99b858f235d26d604383ec936707ec33144db89b2266c47f84db1369136652d84d911e5269e16c8db693230f0c1df95451e2a29823eec3c1077e1f744c888d91366127c91689a697ef0f0c5fb5407aaa6171c2e189c48b171ae42c5494d8bce501a2c5c3c30b15249e1df83e707d202242f643318662257c493894c95cf0f0ca06497986f248da4adcf6b04d523061df88c0929f48e44dd49258516198a455c40307fa1d0429643518d5a2b9c455871086870d0c4bc8351129d0d0e492895b068624e2492c34b124921164228e8aa63b163c98e9336a8970564a5a531b880a4c6c33e9518a65f1dbcaa151c985ae0b8c1da51af838638d2357c2f50d5d25764e889c112ba51d4490510ba26a393a87fc40307fa541c296499f87860f044cf4351856e0d444924c138806304a867c6a305f643fc3624c138d7e433a5ddc373246d147e37f8f0721de2eec28f497d8d72504a482c96d1302241446ac98911aa26041df84a512fa4cbc885490583322414a2588d48a2711dc8d78513128111de35183c3078222c442b8c1312fa1afc23b878309a61844387451387121b9c1e083bf23961ce42808637092a47244bf8513120913c61e086bf09e1304e2508c128b17189c2ed858a8bb30f0c1df85d8933f0abc35e869e924f0d0c49347dd91b226443ee84a5133d170635285c10d89556616d82e7076913be1e084ee837b082c01a802303ce0f0c0e186b90b26189c4ab81bd126925664ac81c11379555e1e183bf2a9216daaaac2eb05be303aaa9c9bd0b8a26da2e9c3c3077e174c2db867507cd55464d584a31345553e1df86770cf60f9aaa6c91d0b82245aaa5c1e12a51447e202862d223e18c218fc40508060f0c1e083fd006604ac18f835f2a8e1a7aaa4c405004600bc01483fd00660efc82f90310cbd53ee1e183bf12ae272c0c785bf1e2a53eaa94c3c32a51528e1e183c1055e528a1c2c3850635249649483471249551e36686cf0ee555164e594fb938617044dd45d983fa17642dd498f85b20ba411548d991ba263c47248d791b253ec46b55438ed61d6ca83954191ba239425188d8aa0f100c1e083fd077e125480c81010a6553ee24f88dca76f4edc4c251af8c7646ba148c6ed070a0cd4148523d939e48f44df54e3939a101431889350b1e4c740dd895706a2063a350c3c30d421aa4351859313794fde01e93f6a7e30b849f843a38746541a4c7c4a5131d3cee3048f3a976b0f045da4b5586962d529ccc41927310c261848fa6850f10aca7d4069850e01a2294c4610a5101be218806ea86f10eca71420981760822839c41d20e5496e124925a8273010409c53f185b250da513c149144d2f3e2a88bce979b00f407545fd883e17f2592c03f1799254e0988b24921f0ee49f848c1810e0fa20e1c953122e243c0e1890a81d303a4460553f8b8607dc19786aeaa7b0f0c1df89851e1a244aa9dc3c10d8611f2074c0e911ad54e60a28d3d0276343a164c301059154de097840307824a8443484fcaa5704ac3ed531d87864c72290c3c1077e148295bd52704aa4adaa93d5271c6d54a63608592aa4f090c70f46b58d6a11ea93fd51b24fd3dae01a80230d723daaa28c39528a151661e183bf28b1548e49a86139376184c4e64a6194c226eaa8cc3c3006a008c2c7858b0586079a292c05b0a4954169dc8e1eaa0709ec4a554ab818a32ba5bfc3c3077e193c5bf547d9d1652ac6f84953a8fa06f40df8952a9c30bfc164499f8942267a277c6bb09dd34a60618aa9955234a413d8d98a8d308f449a54598c9a16da290c52109294e7e9cf89caa8271b3c37980f695cf0bcc57348f58b8a262226cc4d911e9501e1df808907d54f2e1df8c250b36313a9dbc9830b8226229d4c9cb13864e7e2e2891aa5cb1acc31652db926e24bc2e2890aa473246c0e08956a3cf) (q (ReplayFast.packedGroup 6 0x13661df841508363a92205c8791102102a23bd23d0d421b121c4c37706961dd446088e9069623041bb8597052a01740f7832d0c2206f41c48477077e0d2c2278ea5037639648c890c9018a1f846658f75258111de1df834b089e3a942cf8c270c2218e42fa81bb037a1b241db8d47011a4b34021879d0f2a3f747e487ff0d421b9c15092e909110e2629c863703760cb430881bd06d620bc41a882d11b63d247e48f29277a432414f8389042211dc1364489915a239223bc3bf195e395c0628ef31b310e263738937125222e448788ac86ef0d2c2cb829500ba07bc4a6844f037a1d6c14d867107120e9c23b8eb906d620bc41a87971f92467415082a504220dda23bc3a70c760a843f48fc908173d2441a90c9233639621c4c32d12760da44ae43779aa233540628aa886d70efc8cd844108223aba14dc75b074e0d2c2278611080a0ff41df8eab0cfe3ad4334841104e649bc22041ef880600cca91829b03de04e43bd836f025613ec6fb8ebd026e23ea0f7c1ef06950a6ea91834b053607be1af81ee8537548c14d85ed06960224308840300660dac8d7812b027213ec3ed88fa827304e41a5436b86961dec1be844d0152035a14dc34b06d207be3bd8139889a249a02ec32d052a165c1a5840507fa017409c8e350bda0224a7d8301044e07ec3318e392a06387a09cc05d2a460cb414a81bd0b2e04e42f681d729f504e6a91826106960efc7558d4d0272082c0448ed719a104e61308403006a008c01981ed275a0d8c095953711f5017614a81bd027238d402e86711c7209ec70f4139806a0d2c4a6859706d60cb414a81bd0806008c01981eb03da4eb4130836905860d8c0958377053617d40f781390c76466c41788db21c64ef42ac86a90af6216c45483890d9e0f26490829912f50e26146840508060f0407b86e50e0a1c4c3ac847b09b10dde146840507fa19c4334873f187e03da1b5c34b129a0a3414a81bd080a100c01a8023006609cc02e81eb03da4eb413082c306c604ac0f7829b0ce2194c61f951c85370d2c22783bf1d5e3544a248eb883df17d409c841503de466a09cc34b089e0a342028403076e30b46a38df101ee04e438287411d6507be1468405080620bc41a879711023b9439887052a6e03dc0508ba880bb0d2c22786c9077e38d47168bef1c5e19c42088e390882167c2d0882f106a20b446d8fc91102206487193bd05420be477286a90dce0e242bd8859115e1fec39d805d09120f220dec597069600d4011823b037a076c14a829b03de184c4a6835d83d60cfa1a1c25504b238a219fc2552a4d07be2258ec90bda4adc1a5808919a6082c11d8035004607bc15b83bf1d5a015411d80231cc249fc11f80ab1d2604bc0ac8df901ba4a1a14dc1bd0476076c1e183c10536310c623871b24750a6e11d803500460964121825506624d6c0f7829b1c990cc61e183c117e238a45f9871a852b165c1a59545280e2534aa641db880a3eb4319862f178619b433b8c0f279630fa0dec23b0696101414a8331052a076c105823b0696008c1e0858b0e2e06f49cf94470b0a2cca0dec5130e521c5c1a5858b04760f04890855f1ef20b6c5f9927d03790cc6aa78630852b076c105823b0b8e4c74198833f266e161c14a829b06860f0c1e0831906ba1dca1a1c20b04764cdc2e3833105360d0c1a58023005e00a4019840b24fe02ac970836b2a761dec4cb88c10a422ec21a1c23b0046551c623836b0156546a14dc23b0786008c1e0871b06ee311c0558ba9049e301214ac23b03b6082c19f93370476082c98e85c7052a0a6c4a58975072a39b219fc23b0b8e11dc0ed8ae716f654a42c9832d0686143419f4593939648644ab43318786008c34694470b25076e11d833103b6171e1a5894d0bb64c720edc3310b8e076c11d834b1236178ca7189ca8b8f0d2c2c5896b17ed0cc60ed823b0696101419886311236178c61e8c3f181d157e5f882451805144e3948c171832303a198d54f0695076e11d834b08ee553c02cc5bf080a0f0c1e083fd273e18c489086b90e52076c02c91ef2a92303c3a983190662305a02cd5550b7e0d2c9e58c0f05a6016223bc5bf04760d2c2028403005e4c741a6c08924d50d2e4c3834d130e0f0c1df84771e1a0d2c2df93b70a26189c5fb451388ee261c105834b0b7e0f0c1df8f0d276e26243aa898d2a7a262c37388d50ede144c4b645038d82076ca8b44778a060d2c2df8987077e244c4c488f50b8e26144c18b7f28b2157c4a0898d0c6e19b41c78bf713161b9c23b91a68a07261c1a6c76b0ed224121a5c34d0696140c4c383b7006a008c1df88bb0cee19c433e844b1d723a94665841b0fd6082c1088e2f105209849708bfd03d63ac46f8856b096a200472c4829930e22ec33e834b069a19dc22586711d723a2c12c892b075e100c01980a91cb209ec9dc936f0fd237c47a4921702551be6616828d08060f0c1e080330eca1c6c7b58e8b01ee0ebc12c86f91252257c05490a328f91fae1df8ea51996015420d85f50fd63a2c4148e2f007e01cc3c58f49259e39623f5c3af04b20a943f58f750a0a332a414c3bf1d4a01541db92e117fa3ac46f8803d012212d4414807291770d341a58503130e0a341e183c1077e30fc7558cd11d6a19ec33a80c708963b2c6d882811de61ea47e487cd1d221c6c45d92c90486) (ReplayFast.packedGroup 6 0x17422582fb01ce0d2c226877b1c7a1f720dec1bd00b20174225893480b30bec07381bd069610141e183bf00b2078449b893903b618c454885030d46176c360890b07d616440fb82fd253601c40dd8f7083c3016417d834b03c2113c33686770c523b2c75a840523360b6c4178e350f2e3d248828d4d16e6397a16dd19b105e3d249678e5e83c3039c20282fb0c5a078484280e7080a0bec31681e105b6528c37286c100b20abc011832d06d20dcca5a831f2a6e0bec02e88fd11de433c47f42db880a18b416d8f6885f7039c1578597069a01643948c0f05b630fc93e86770b0a0bec0ed434d81ce01740de85970896076476489352a960bee1a785ec852b0efc1f6834a8523015401d8fa91815039e073812f037a0d2c1df829500b20bec227867705220fac054913085f70a5402c80e700ba101420183c105f618b431883450ef636dc99f84f6868b13c41a588c1119202a41a2899913361a9c886889510ae0d34a138db702c60cb41b2896f02220e144b0434d89a61c5438783470dce25bc3ae899c868b0d2c46083c1077e1ac44738345248612545d843458696230405494271b6e058c1968365119e04441c288ca85f7039c14a87290e4e06f41a5816b01522a54463429581ce04bc02e85970896310c62381d91d920a542f682fb0152353c1a2834d0d7225f407b87790e3236da1a6c0a907821dec1b782710226161c23d4345877e3ab41a58539089a530475b42fb80ba112c0de8934852b01741df8ead0896039c09781bd0696082c0448cd3007a015403b878b0f2e302c6a780a91269076602e844b037a16fc14a939f0b1e076449a40e780ba06f41a5840301ce16fc14a947500b2112c5fb858f273e03a427e81d91182137c75f4059852a06f42cb834b00b2253431492da80b30a542df834b00b24e7c085c0891c09039e085805d0696100c1e183c100660efc14d8c43188e3ab417d88c1010e3f9c6698ebf007a015403a878b0f7211e426d871b1d26055447688f301ce3984851927b1bf10bee02e829b188e310c225859701d211e41a583c11fce113423d86bf124d0a6e1e08677053603a423d82f7880a1aec35f862c85372a541a5410b86960efc4da805d1d9230f461f8c0f069610140fc844f021618b20fcc3bf07ce0d2a02ec34b077e01740fc844f21010a461df8eb51d5649046a641f986962a5447141efaa0e0dc41ca90012a8104e61a5844d0fb9044e20184f71b6d042e1a5844d1826236202ec113052a0d2c0f79523139626ec352855900ba15ec429889525464434362891b12ae0bc404481d7044e042c471405d822607bc4e6952300ba0a543088597080606ec13880a903f217b474881390e1a13ec75e41f983de044ca91805d0c2206ec13880a911f627340de85970696100c105808902721dec4d884fb074e13747468ccd1cee0a920f7c34b089e0efc1f4834b010e4cbc0f7834b010e0ebc46741ef83de19c41a5808703f206f402e932f052217d41df8611089e01ec14a8e89182a3a2c1b5837b286e20d44168fc91102206432195351b4a031469e9145290e1222148c34b129a044c31d83c90eb209cc01483fd0eea550478a8d2883f30d2c04381ef0ce22534227805d1d2a3ae41b588351f921f3499781f883df0d2c4a6844f00ba0a5430881bd0b2e0efc748829b1d6a19fc31b81f9075e47aa089c05d052a165c20283fd05ee044c60b8e911d2a19c432f87430ea2504c74781ef13621c8c745853d1d19044e17b805d052a18442cb834b080a0ff4089844f089a26ec14887530cbe312c0f742918ab2272c3528291037a24d44ba877905f61bcc2e0899f1136255c42d83450af623ec0dd8f0a82270bdc383805d052a18440de859706960efc089834d129a1d3c3b281f900f650dc22083ad075220bc41a88db1f92186430d829f0bf221dc42f8865112622d42e0873913a10d362cb89270695044e20283fd1d6a30b475c86710cbe1cfc3a98f07133e044c4ba42f78e0e017430881bd06960d34227876506f63a2c17b826b29a90bde1a5844f185a253414685f51ed603dc38c8eb105ee1be46a3434d80ba0a5430881bd0b2e272c4dd89350ab21a941a685ed123630f409c92a31136216c2bd81bb129e0db435e94130ef10d36352834f12ae443444d885b2a5a15ea0f9c34b080a100c017834c83df0d2c148844d08fa1f7202ec29500ba07bc0f942cf94e21f72148c40507fa47bc62741f38e5606f42018033126a0de41b3952b11f507be395834b08060f0c1db83c107fa0a3422787630e3630fc6168fe5186a19c461d8c4f0a7a12bc45e915c80bb0cb414a8597069601740f7894d06ee0e240fc84d908160a541a5894d037618440de82fb08ee224c44a885f100a22bc42b8291122e247c486885d03e60b3c1d191a712410a460fb88770b46169c45f89bf128624b434086830bee1c4c30b886d1eae4be49c987370522270428f896289b3165c14a805d03de0e241a5894d037a100c01989bd123a273c49b857910ee2564430837306c6215c47e812b12d23434ab041f9852a07e446e891c83f307e4205c9711e2224420fcc1f905320bec48b85c1276a21721c4c3770696165c14a805d03de25340de838904e621bc31b834b089e06ec1df91b5155203141f443898696165c14a805d03de113c26c85f5037a0e24398840b0c85)))) (q (q (ReplayFast.packedGroup 6 0x44748ea42cd8e060ca2164c67720c10b1601186051e9e19ac204906085630154794881924364f9c98a429b8e86414a14ac185218d07e625f918483e71564a97925483df09a48c541e18c36071c1a382a483b710ec95d408184f6084411e808083871b0c16441bd86ea49f20cdc1fd0ba23bea0cbc28523f504e65688ac305322b3a089c197033206544f3410b88c2118c84b8aba81eb225c1fb85c1059a46b2077c0f5000a03ba082c05b083a40e400290a881ef1ee488140e9a2ce53f2073c481261101766de80d280b315d4425888c806b1044913403396de3bec5b8402f868e0d42014c097051d008e01480230ed254641a5402380b200a41a5802f0bbe179436e80e70066008c01a89a513620f0424f8869132d008e02c8023077e0abc61093a718722fc4243805c8067039c01486cd115600cc07b40e780521b341e083bf092a556ca83402f805200bca838757118900be014802f07821ad446b405980520d2c1df955c806b00a4366834b006a008c1df85df0dba07b407b88ab00b238b471984871349016601486dd0696177c1e0805d08f6016202ec9511342070448a4059a47226a424f8992806700a41a5803500460abc169868d051a1b8c52485df03da253c5f8402f86961014201802f010e49aa014c34b080a0efc02e803300b200a422680e70c5a173c1f340e780b201741e183bf0cda19dc2db402980b200cc014805d0ef61dd433b945880b300cc014805d06960164aa7877a80b301640cd834a806700a402e80590a2600cc4b980e7055e0ac44aa832f12c9039e02c803301ce26ac02e872108060ff460794130da63f944e489a30a0e30ea073c0590066271402e834b089a13bc5e18995181e1b4c25089a280670174393834b0da2303c5e1844d059d00a6014805d0e521c9c3b39559059e303a014c05d06961014073875b0c6218b409c81bd038600a408593a88053039c202805d0eb618b409c81bd0c621d74367834b0786008c017802900660efc2db90310e7e0ba416f82d701ee0bdc089810501d1070e073840500ba1d6c3168139037a18c43ae86cf08060f0c1df8c3d038616dc39f80f705ee13dc75e811309b5070e02c80e70eb6270a0dec05d0c2201641a583c3078216fc2c185cf063227144e3895512ca1bb419d945681cf0174308840501ce16fc33b86310c5a1dc409c8345053504e617f84050c620da488f40e783f20d2c227844d0ee101761a5805d0ba6016409c89c700ba0d2c2278403077e06f43b789ab01ce23dc27d84dd1d4e3ac45cb8ccd010e550a073c76f01ce24bc1a580a92a26550a0dec059138a04e44e386a300ba039c497834b129a24642278973053225140de87590a3e194c4d589650cfe0cd437685bf0bb64a6c4db889506aa215c4aa871309ba2eec47b41bd80b20d2c3ba819b9182237a09cc05d00b2039c49787650ec626ac09c897911ed04e60cd897281cf0d2c4a6844b006a008c11d85c706b9017602c834b00ba17644e1405d81ce016402e834b0b9e270a073c0e7006a008c0f581392a4638dca348e608273039c011803503d601748b883c3078204e46218e370e363a4c7308245126904e6073805d22e2008c01a81eb07860f0409c82af0d7a1c6c1628303067e231a09cc0e7004600d40f581c306620cb41a1893480bb039c1e183bf03e64c74530805d027230fc52d95230b6e555c39f899e827301644e140e786960f0c0de844d01ce0f9404381390f06236209cc1bd01ce03241a580cb07ca02241df8a6100ba3aac6a68db123ce397a073c1bd00b2039c4e2834b089a0f041df9551245a237a073c34b037a11341e183bf01ce3c3c3bc81ef0ee1039e1a58295037a0ff436880e7089a10141e183bf03c202a447d81db02720b8c2de87450cc9076e05481bd018e1b441a5844d080a100c1e183fd00660efc16982d70b7a203c442819101ee049c0ed877b09f60ecca8741db8696176436883c307821c6c4ad4139837a0d2c22685d903b623ec09c82271362554c0cd8910844f0dc41da41398696113491b813883f72cb471941e180520ff45d280cd01861f7423e88e319ae1dea0edc34b037a0ff4226802901520334061839712f21dea073c059037a07841a5844d080a0f041fe83bf03f633240ed80e7138a197c3a184952aa1039e1df8c21184a026c1a581bd089a0f0c1e080e70ef61c6c13740e7813608ec1df83a701ce2f4c75540e7869617640de844d006a008c2e780e71f3d076e11d8ff10f3a19441a5844d00b20f0c1df8eaf23be270c38385b70b7a1dec0ed82e323c107ee02c81bd069611341e183c1077e07ec4e185d926b216f448d82e92aa62ac480c954083f708ec0de80591f62089c66781fb028a02843ca881928d9089e1a5844d080a100c1fe90730e8614cc40780bf190d07ee1a5844d080a100c1fe841b083a106466a8c87199e1d0c29980bf101d07861a5844d0476100c1df8ead19a601540fd8d4f03c20f2c94983cd08323b3424090431d8907ee1df8ead018e36cc410904483c316bc7f841db869600d401183bf138617642e7955e83b31e5c7fe41bd86960efc1f48d330695039e1e088690fb901764c88ec880b30d2c20283fd077e165c02e80e700b2112c75681d91d92076c75b81bd2a9617b4044830103ae334c71b822700aa535c0fd8f750cc620c496b41db80b2) (ReplayFast.packedGroup 6 0x47da360c6c125ce33540628db48d8310446cb854d087e20c47ba8dbf018a32b22dec5bd0d724b7402d84110a9a111c4168f2924e63a1a35cc05d0b7a4b7435c8e3919aa153459680471d8e449425f8e9504a20ebc15c814726e61f143e1878d200a3ca4a3d835717ea448c06c8313263e37ea35cc0710a3d1abe21d80d48cbb459c5fa45bd8ca6197497385bd1baa1534223882f1e924b3c6d145bd8b7a1aba23bc54d075e11dc22345bd818a16f465c46af818a33e232ec6530b83153422385c1106232ac7ba8dbe8ca7197497386af0ca63342324c43b0c911ac62a2849c8d073d2434146af818a36d4352cfeb105e3d249678d988d43011c06292df155236646d2936f1afd1a0e6d092cf1ba5197671a865d0c651a061d793ef1069197603886538cee10ec087864987d228da31dc0950c7312fc21b83688c673634314c0c5194916dea648f168b5f02b448442a982da4d0202ec05d055218a42a585b7082234845d38ba31f2a16bc696462980ba0aa46a446278ce22cc22ded2cf0fc64e3a2dbc05d0552353a283c54b226a3782154c5bd0b6e141c154805b0a9610447ca8443226a5394417882d0f1a3ca4891816d0b16189c72e8e4d02b22fac06c8045144d189e2a5805b226a44f46ed458b8a9644d470f42a98a9610447ca8443105e140c31182551e9210441dc81ab237e0aa42c580c51791188e0628d988c2703146bf45e3847a09e4a9287a28bb30a2c33045d3905e20dc814878d19b613a40778347034d16f62db85bd0ba3016c2088e61299249ca2e3c7b1144d17060628d948b7b2abc28345b78b6e16f42e092851cb517069788e248b7b533473e45b78a0e16d60628dac8b5f10441dc84430b1620ba2afc54b08e23f1c3da80ee8a3f10eca6945078a0e52f42af851e8b4f0a7c003801309aa1abc079459f8e1a40222c9c6c90d960f1a2c5cf4911b609540d585fb1e6a4f449c9911d237e0fdc2b885790e1209dc258880a8af7043c4f4455f8a96104421f882f11b610441dc843b195e4f4488e84d507d24f9228fc507297a32ac2a58411087e20bc41890290f1a20f428f455d855208da2adcef305022cfa283c50725ce333228ac4110772447425b8f4911b6095420883b924b24f442fd911d24aa15c42bc86eb1fed141e8bc8ca889e30ebc9e244df84f644521fdc60307f5102e446882d1e522c220eec43506f613ba0abc0552505017620581dd02ae10448b0883719b620b441388190a9618146908d4d0cd6128467d843909be352c99a805c89bf12bc2438515078e1cc42cb8ff880bb18142089161105a19ac2508cfb087220bc7a490290876137c68781831c4e34b402e94a1035609cc74b83f91eb1137e302841122c220b433584a119f610e45d18ba7105e40a441a854b0c220ee409b84b507ee4df4272846b08de1ba43888743114e3fe440a8d2d0b2e156c2ae44a1965a3d6c21a8d4a82af12840ab80c51b62101659694c31d860efc6fb41578822458441b8cdb105a152c027815727d2101226cd0511cb9055e2089161105e40a43358047012a181413394b5018a412c633812f02b2160c2be87070e3e055c2779303298637d2202c66b0c0a03146d28b2d0809128626c84a11c69136621d84f1095a10448b088311eea20bc81484dd2582136465e814f1d2d13660a484de83bb102c6a484d90a9a350474680c51b5a0774596950f077e3aea23bc83719b64dca205c4770816152c6a88d21092a111a205c5070815147e0a484711d2e03bc8a784ab09660ae4a2b45078a0e10448b0882d1e5220bc3c680470a3e52d4062815908fa537c6bf80450a4311c4858451f8822458441b8cdb105e3d242a58513259e4fa47264513a7d23a52283ce3929be140e0628d8c88171044205916088ef11dc7f544f187820352250cebd09423342277c43523de3d341b441578a9610441dc8d7f012212d40ab916083bb079475d83bf1be62fd40b781dc89bf152c1338c670e0e524c27244dda97a329226ccccd1c624b043c88fc909b2136e6a08e8c89b3084496844a1a28e45649604495905e3d24244d2cf1a5911f6ab48db488ef20bc7a48ec11c624b3c72d440b88ee20c47ba882f1e92102a23bc8311eea36fc652440d9c520ebca82440ba5823354204d2cf195d10165f38f5a88073d2431143fda05204dc25a83f709ca1ba486843f78122450a1e5c72f0c5907462fd8f1c8047008c0e84061804601820efc02303bd0f260118bbe8787008c2da43c180463d3a081c02302050efe01190a4876f008c4ea43ad804652ba1d4c02326bd0e8e011907a872f008c32e438980463f5a1bdc0230de90dde011919e83ff008c0ff43718046435a1b6c0231e810dae0118648839f008c0e743698046103201bc023006d0d969c98fe91e390d863a1855686bb0954928434f80b64af20c2c04f08760614594434d89960d845f5434b84c6493a1a2c23f04f617fc43d433f8b2e170c8278662867709147fa41ef804619ac7a7840903dd0cd67fa8fe9277908c643f9066823b09e408e417d911a15d49fd411d862a12ec0be908d0f461ee47a4823102390cc62f9923e863f11c48e94319905e40a437b4303801a3d12180c82f105a3d2479486db001e3d1217ec6050cda41ca17dcb3101522a9a118c01304610bde1d08f85052507862ba821303c10b6ea4d8b82859f)) (q (ReplayFast.packedGroup 6 0x16bc2089161105e061446d81bb08220ee4696911d27a213540c741859a9e354c0c284a10a9610ec0b592bf08f2155ca308aaa830b33ec112866b22e215fc027806904fa098c0c4834b231641ac16182bf0e3e1a7c0c290db091e139a13ec83719b6152c13e43f780ba06d40ab902a85b701740da81571a9107ce1398b2882af10140ab81f30a960b6c89a805b227a10442838bfd1f2a394216dc51f1146016c89e854b08223e54221882d1e522064891816d00b65394112857f009e48842408ddb180a39747268435099609840ac85370252049c37f80e326ce41aa0f9c40502ae0b6c0f980c51b6107ce20891610c6e06ec72f81f319a10b6e202841122c220bc0ab83b905b6188c2fd911d07ee20bc46d8f9527a2090c26b8613018a3694338826102b229e216dc405082245840ab840b05b618dc0dd843b048607cc65e826107d2189a0f9c82f0bf6236c79a93d104861c2c4168819105e3d240f99314880b055c20285d1a5e2396a292c54d27d110160ab85b50c6e10441dc8c33185e33344468e5b172e20bc41685fb0486236c7a4911d1032463c30c914b236e1aa42ac885d10ca1bac22b882282af174476485d102ae101429245d182ae149493085d08df320b47948c448a4b1494780805b29ca0bf477e46c5899218341b44525a4c23afa0abc1571b6249846d941578a4a1b14062841122c2055c66846c5a4c203142dbd4bd19a5168671d803d0f5e42c2292cebf24c23af2205d179195d06d602e81b50a4a102c67d94df1aa1102e6b6840b1a01149629285a1155216dc2a584110772366422385ff105e20d41fb8fc91afe4f3c5fe8da48b4310446da8aa921823c5a292c54d0b4214946d645a19b961256a668e7e836b1be402e81b5092a35446a584af0a96111c417905d1a5912861318c5c892b128424a81bb08e2063a24ac4a1297a1b14372854b092912862508ec11d7647e44178835105a220440c851508220ee48db8e5b0a1f09ec88e850f1dc91286250917908220ee475f9099018a32d467580930bfe11042a29165106a12ec7e48c9b279e056466044a19dfe031487a8cee836b1be40da805d094216822d3c273272916862a58411077235442fa93771056343c41a8f9503062204a50917918ee159413986410b4220ac41a8fc9105e3d243c688db1a5a546c92c950127a2169c26f46f980ba12846a446cb8f1a3d2426f80f1800e03c210ec4b3005d06d602e84a11a92152c20883b9009e52f46a88d4f1a9a2ea463b8d530092089469684470bfe20bc41a83f71f92343c9e781831a7a1594131818903d6087483582c3036a0e6ca164629a79e34b22dec0c5197912862de84a0831f1534208843f105e40a4a468831107a05240c7855e8b7b06ec208854d087e20bc4189029107a45e428a814908e2157ca46818f831e12aa28ac0c51999128628a84a10d8914568bc854d092a1b92250c05522ee3af224ac411077216140628caf19aa3334221882f106a12547e48c9517fa4f3c65e4495a052426409783f7096a17cc2728707220901760d6805d12110f2e2a685bd1a05017602e81ad03960f2c24a854d082210fc4168819105e18dc6908ba71746352c24383c70a2a34b224ac54d082210fc4178d2104aa12fc21c809711b60da42f986f887970f2c6ba84951a0a2cb46b783bf0cba346224ac09707820edc2628d6f241e34621e5c04f079615346a78cfb0c0a19ac250882d088d0f2e6a781ef8872181433583c123de07bc90583ca84fb4fa469e41fb973234b20e5c1ad1a42354424a8fea835b01740d6827d03960ac40fd8b2d0d950ac60e5827d056218dc208854d087e20bc41688190c521c0c24383c70d9203145e285151b311c0e0628dae8c531534208843f105a206441792e70c6e333c5c28b89090e0f1c28a8cae856309f415845bd890e4a7a158c4111b1a38cc2a6843f105a206497a8628839709f40e581fb009e15345968ec31d8a0ac46678047224a3a3c9f487c31e521362158c66b0c0a2cb461d8411007e35947da878902da05bc1588f5b1bea0ffc0ad9369024e1bfc0718f7920c1072e13e804f0b7a072c6d88ec322521b120e5c04f0e0644a4374854d009e1814204866b190e011c8928da504a236649f487c50f9e41842b581ca8e0730ec6d782c51d8916f671a85bd1c6d09f613e8435097e47dc41685511149178e2f190508b8305b4a628c9484fb170413e92e7012a0ddc2f984110a9a10fc41788db0e0a1c0c6cc4705812a0ddc2f980c511b632bc381c2490df3186437ac707183917062e08095076e4b9c37446f38e864f0c40b46e99b661b960628cd28b8302541db85c082331ee47a481188d9f181483046cba50a3972362c0c519a11b0613592de8d47323c67883c123f2131441780f7193d16f66c68bf305891026302866b058a10e48f741ad80ba16f40d692dd035a09f497384090a9a20ac4178f490c934b3c31145a3a7d23692204c4d3077210ec5c28b8907d2043c2a6864911a228d4415876f22ba15443b1876904aa20b45158ccf147628e4a7683af0bfa12dc351947684ff20bc7a4840884fb45e431941ad8d8238e432e8c4900b6023c20883b9250a09546f1815b098a47dc8d28835105a20c413f827d1f923ca440c9123253a41140b686c9024e03640228781035a168c43388030762083c152465d8cba) (q (ReplayFast.packedGroup 6 0x11a40ca80ec892b13e41fbc4fb0d764ca485143318a2a0fdc2da872307ee0cc487e849486631d0419883f7077e016ca72940c86631d041988bfd09b20fdc74983af1cfa16de8288279047e4aba28ac7230e820fdc198804b0a2a512c6668e8d00aa38ec10c87911cb63f249cd451589b20fdc75f44d987ee026c1e2815709b236b4517851489b317441fbc71b0b6e0fdc198841122c220b479484d9018a10448b0883719b6152c0258db3289605249658da489b31044056945300b6188c05a84d9155116de1fb833101360f140ab871b111a20bc2df85b7082201c421d83b9078a3e542de826102b203146cc83e70e1d16f62de8da48b6f10447ca92f117fa39321fbc33107ee1c6c02585b72132512ca5e870d19790fde198809b082210ec1dc83c507ee451c2df882f07d61c6ca5e8f95036a32bc13081590e1d189e9788cae8b5310d487c447d895e14f47008444866311f41988dad018a11f42d487230b7e08a467686271d7e10ec2df83c507d62bec6668f3d0cda3b02313c88d0aea456c41a9385196916a6198847d1b2245e40628ca889bb336c9f4447d86621c8c23e84dd008e03142089161106a3f240c4821305864b446d9944b1b49137623e85bf0312104421d83c507d608a42a59161106a20c47e48f750dfe05640a4821314cd11f628184dc858715d42a5888d105e09540a482c28663026c1e28157066211f42d490fd1d8116a604d83c502ae0cc423e85a88c2700f485a45a980b6062475f83bf29ca3aea23ec41122c220b4794805b232e02b423e841122c220b4794805b29ca062431184d9877e13622c5c05b29ca062471b83bf1c650cc604d83c502ae016c44694e5232e20bc8d2803511b609cc2cb858b1c623b041988eba8b17152c02d80350b2e4694139888d105e236c8cb94e50822162c92b8e5d0662559a278c2551e390b0e2388e0c857f14e49b941d184aa07420c4d179031106b610c93d683131d040d684110312110441a8fc9105e40147a488db057e0b0c062862703110b0e3a081890822110441788db1e92401441a8fc9105a3ca40d682bf17ea1a8c06292e11b490afe64a92e1026206d402583af27ae09641058caf1e6a0c542b591bf1fc20d5a0d6d179078a026c0d681890c221d0439c8411088220d47e4882f0f9e1ee446d84d301ba04c432e863304aa01142ba82131e3a05f49689155038e0a941fc85f90d5a0eac8f8811a84fb16fc1148ca5042616a20c4c2bf145e0afc30981890e824b8402a8e3b0f1e409413e41898e824b8420886a103120b0c70d8deb1bc21a0422042c39d22015420882c31c761e243c78819204a46dc24f84f08d4309945ee4613857e01c41e28741013610ec0d685bf04321c541f5822915f6184c87b866d1bf5184e038843b078a026c0d682190b7e08a41f586a10c26086403885bf04521b9487b8e948dcb01c41d78af31b722802350c66d15f5184e0af813114cd0d1668893e8857f1a8430982bf1bf21d049708411192a031437287451afa361c2cd83451af51d1687e92090dd309e46f146e58e8202541db8d7f00b6539490482791bbd0afe30986a11bf21d0413282bf018a1b943748d828dcb1d0437292dd04ca386c374c5851ee51b9604a83b724c2360c7dc8e16857f327c93082be8c271a8464a8df9078a026c0d68741012a184c02d90fd29ca37d41db8dfa8d4715347f58d1109e11a861e287410cba1ba435086a30dca483c2df92e10876099406283eb195e32f46678315047e18ec3808b228d4736cc3a092e1012a483c6cc8da51b5e4dbc1db8aa88d431d0432e86e90d421b9402780c50d464b8415f8cf7196e4f3466246a3812a10241db86a28d431d0432e86e91b661d04970843b04ca035435092611b611ba61e2809b035a1d3c37483c5013606b42df813108761d14892815f008e0fac1148a67042632923a2d4ab078a026c0d680c5197a1d14652474f990e011c6cc86e9224a36346d2874584261d12313c6271afd1c562df843b078a08a48fa871488d739842358db28e8b08f4022925d05724a9c3f4434f88220d3a3a0c71b1be645e4666888d105a3ca45fa85b48e7715b497f4737808a0ee402d85e307f21c6238dc723111a20b47948a2f0e361cdc64a433184aa0cc478e47399bf2375c2ba91491bb51cde0628d7f20a2376a391c09b078a055a38dc41106310066022801888d74bcc71b4319863211021fec46b07f91c6609d80dd012206ac18a87810f763efa118c05b04611c5622583eb15f51c4e7e4854518e11c4602a87111ea10b6e16d92d08e231e2c3e794388e1f236c121911d27a2135c539470d8a9604bc446883719b64b2a382c43b078a08a41f586ff8dfe38a465283af04322bcc57d876f15ed1bfe850821325a232f237ccd8d22b6321a362c21325a1189e9788dda8c471be444645a987d6334c2d0c58f15f10a6e21a829a8a0f10d40ee85a92235135621a86c4899310d429b448f89920da2205cc0701023662202c437292906160a383af03090b6e7f68fea858701542d042bf8312063e0c78fea84fb1494749418fa5c220d47e4818f057e0ebc13e42bf90623dd44178f491c9a32f4a688e9484fb102c9dc917919a9063e74983af031d06d68bc8cbc831f398474993b91d9906262c282651ee5061641b8cdb0a9a069a0abc3f705b601740da81571a9a) (ReplayFast.packedGroup 6 0x12fc1e080d2806b0f140ab821700b602cc16181f1232e35dc01a859d0b3210446b69161106220f45ff817702e620bc2a58bb9177a023c1dc805d1a750b0e0f8821700b60f140ab80b30abe16f20f8c21700b602cca7282c31ad222345e3882d02de0f2c68a405d80ba447425881f1069d0f2e265858a8587085c2089161105a206491084811e523c5c139904500b62ffc05994e5299a34d42cb816d0e860ff210bc3c502ae02cc20882171a024584417878d07960b0c68443cb8166085c680841122c220dc66d8831107a20bc814854d01660524238930b1d2e129c1e5816d095a12042d4455f8c2210448b0883719b620bc814854d00b206ec0a484710abe3a5c0d3821d229d085e05982171a91135e302866d0cbd085e26b83c502ae10448b0882f0f1a02cc10b82c31a75085e2089161105a20642c9883511023f2441788db2052152c02c81bb01660ee4049805d0c2a4e947ef911d0bf6496412193d1177212c42ae82168c2b10448b0883719b620bc3c6854b00b206ec1dc809300ba11c40a481a701de00bc8a744d78822458441b8cdb106220f42a580b30876135c2ab814908e20d3c98581a7229e1b540b683a70e0e3f2c59444d7878a055c21c841122c220bc814854b016611c49be84d71a16132c0c190fb253d135e2089161105e40a42a583b900b206ec30a88db1fbe20b440c8593106a3f247a4809300ba44742fd925904864f44258855d0556085e2b6821709ae1e1c3f982bd0abd18568b0883719b620bc3c690290a96052423893e9034e03bc74b914f06a312cc1a845bda32e35b22aec70b0ae61852155c2ab0ab9085e10b83b1054916d60b681f305410fee04984b907f5145613185148b474bc469645778cda1b3a2b7c01f2449123e304848e8913181c9ea44858bfe4e0202cd44901660164690434f88e212aa0f8c6d90dae07c202ec4b307f50166059843b215612142b7805d069e10442a3843f106a3f2402c94490166084c2448d4b031e09cc713829e8adf02cc815448980b218141a7944900ba02cc208853d095e111441a882d19f63f24413805f0426116633682a98872389c14f827305523bda1a7c05908b20d3c2a68447105a3ca45fa805b27fe512405990511a6a0efc685434fa892017405990fd042634ec11e834e88b3016422c8485016651242a68447105a209c30280971a920ddc1e08d4b098a4e6468744858a9a111c4178f49289202cc2448d5088b351240f0c0b319f507266968e271811016602c81e103910ff621a8537080e19a20e4d4490166072468394cd1a71072602e80b32892223441787cf04260ff469c8d1f035601140e443fd8166512402e888d106a3f241098411105a209c2a384591aee4b444179029176e2ecc21d83b90ade15dc68f829f04e62ca40b693b11ae2060c68d83fd26f9116602e888d105e1e34161d195232d078602c82c300b9071e40b81f902da12047c1912280b3017402c944902fb02cc6a74059842622342ba825502fa016441788350d92166446d87cf1f9211fc0f08617038e17341fc85f9054e1a9c97f848508da037e06f84588b17206491084811e52448c0b685a88a3f484c41745158cda4912264c4c306d1100e15c815101dd0cc638b8772857f3bcc20187a280bb512402e427d82fe2ca2119c7e51c3d072e05680b3121106d683e8d70831f1814119405d878a01720c4d1351cb902ce05983310312056c1e281b5031e011c06280ab0476072c84c91250ca61c9c89c84c883970cc40c4815b031e03140da80b3098a10440e592e1057e14e4220883719b6168a0e5c09b078a147c0e5418f836a0cc40c4815b04fa42640c742bf89f61c1c28a8db284fb06d4198818902b6131404d83c504fa072c2df872709f644e429c8447106a20c47e48f750e0a512c01c840f19aa4ff466742b182b61314a3584fb0c4a00ac851427d836a026c21d83c5039616fc13e822907d63f4a0dac331036a0624062815b0562426405984111b660314220882f106e236c66d815b25c213146d28d99075e4f4438382bf09f506d61e281890662056c158843b25c206d40a383e9021e278228ac441105e366446d93d0856302cc198818902b60f1428a8047018a02ac158823b0a3e0efc89284c9899236ba28fc5bf240e36cc8a48d988a2b02cc1988189098a10ec1e2851507820ac48bc827c8a2b02cc04d83c50df2017227cd3e91d2513262a28447106e336c418883d105a206441787cf08224ffc24393e9001e00041e384a928e6362a1b3d0f5192102ce198818902b602cc84c861101360f141b386b921fa53347314367816606241df805b29ca533472e40b38a3e0d9c059833125c23a4c1d7818902b6011c055823b06624b8426444d98f5209e483c44c9878a4ae48f540b3866206240ad836725c213140598bc702da04a478391530902223441b8cdb00b6465ca7292f1099214c429b8539086a4fa472a44c98a4a3a3a059c33100b653940c4815b06ce4b84262841125e2532c8d2844104e620b4794881901664114910816d0b2e12040948f071cc6198426486711d010d9e198818902b6147c02380ab04760f1404d805d06ce43f4766858b04260d3c73043678662147c0c4815b098a0f1404d805d178e05b409380d9111a20d47e4882f0f1a04a402380ab25e208ec1358e1f06ce01141099313054a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc76302809706ee00d475942bb8782130c2bb866d0b021624795420f862a2c9a0aac03502aa3ac20f2c20f05321ff41ab835b10121bb418e41cb806a3cfc6654155816646e43cc87b1008200d40aa85211be105568dc879b1ea640943cc87b10f3a1f8c02081530c2200d4088815504a611c42a48a270b3a100c59c81a709d2004c1fc82bb070a08dc72c4155a3721e6c7a9902502a6184472c824108e215242ce8b39034e4fa41a884e8816701dc01a81cb0166357c9308e4302aa338c9798e6e82ab00d403b92611c860254630866b0c0a011c0f28e0901ba05542be858305523bb4118812f027652d474542a989aa13ba0aac0350c5e055473741e5808e00d41df944b1dda3a2c0a3854303c902ce0e580b329a5055613387371d1502ce0e5858b006a02cc02d841d055102ce0238035077e512c74581550165072e01a8eb1083211540e580350772138c0228ccb1be2015404880dd0422164c3c580728b27006472c44e3806a38ba26cc0c51b55115620c81cb077e00d422a8c8b21ea370a22ac3bf00ee19ac3028035077210e41e091ef095a13342678455199630a4759805504223de4316862f1cb21c1c11d81ab012601140a4853f00e61e2c81487cf09c64f7400c4455806a329c87a8e44839700d40e58daa883301dc01a92611a8d0f1e02d8035215e2fd470542fd82f249e203bc077006a0bf41b3cb2d1d650cfe9798e58855352cc6f840b381660ebc2db40b386ce39c203bc0351d6a00d46d5861100ee02cc26c80350b2502ce336861100ee00d419f83c71d6200d472c80351c5e084c966879d0c0a3f243cd902500be026c2a480b31d161ca4154433f806a3ac43088077075213643368439013600d472c8fd90a921e743ca879b1f9240947a984550b4e3a2a154c439042606ac78f92cd0f3a3f2419f8795104e11fc021809b006a2d9c14f85cb074e09cc36a8b430ef63acc29c8419095e0aa222ac14d184e30ac30291ef011a18441e2832d0a2a414c3a1873f1d6649c4981934f25f2115435586010c0643422d3c3af0b6a49e22cec14d23ad164e8378cca89b300d41208e58878f094c1208e2286eb09e411e92b085674a5415943678a7e0792161c0ad01990acea2084d10d161642113c087147907c626c9272836b52e43314077836a07c46838dc91ba2089c6488219007a015403b878f204a1e2c3c680351b8a052408783670a924fa41598ed51b9a4b0c7498d85074e154c0ac8112844f00d41e341f1836a36c411381f1036a0dd406582c30b26099c6c682131b4a0ebc64382b91669164e0da822706ea032c16181f1036a089c1ba866f045236341098ade858709941614375806a37040a484710a9219b46a08e8b27d20ebc3e288430f1a1c1c07791a3057209946c7422799f606d61138375018e0dd46ba8d6b019231fc01e840f0f161e243c6881900aa06d415987430aa620ec68d4375806a3ada113c1f106ea031c1e08605006a0f146a08e8b0cda167406283eb0452164c66594b11112509c5338845099e0c8c576833306720d045798ae915fa0bfc113459d878210e413280c51682085a2ccc03708ca03922c9c22915ba0ff6a588cca86eb07c41ba858a86f30094092437587fa0dd4064816b257e0de41348f4a86f308a42b5826914c652c42c98c7c86eb19bc30280c90b323d2c316837506f208a469094a1157116666a6856b0b273484696871118ed0ff61fe826301924afc6a48d4d18ee34f401e840f075e306c3c743fd8cde0ff40b592bf14f1162e01a8d468acb1d0c2a985328abf08fc1288e228ab308fc72c43c7819637120f8c1f1078e363411e8d98878f0f1c06384119c4e34821e3c0351c5e08f472c41f183e201c411d8035078e36ac67d8db30587025421582c2878f0f1c0638d4f0476031c1fe8d2d047e34f21fec66f0e52468a1e5c2e31df61fe21e3c0351a8e3adc038823b0872025c161cb410c0a0da410bc605213219b490687171a8247bc3179271099a05920f8c03503e236ac67d80cb190d07c60f880c903e7031c63b41f1806a332c0e5c0c51a8d05f61208cae80b31e2c3cb805882ef1e5c7a48b7281ff09043cf40b3a4f20ebc0b681f30539017693f8faa806b512401a4059a4ca396a01ac1cb006a017405980591aa2352c8fc882f1e924ffc00784df1a59016601a805d00b202cc6a78d511a9603fc2c293ff1fd6003c41788351a5a3d247e493cf0db634f411d8c5c81ff02cc02e8d510a8a10446a68447106a22040bb4035816633ec0be8feb106e336c41a8881016601746a8854d086e00d420883c522f24fa463b8d3d0aa203fc512930b02da404c2d3856481ff12fc0c1914d02ba03fa0bec17d0b7e017402c80b31a9e354c6a8854d1a5a111c41a8fc9279e128469e417d82fa07c4946888c83e3017405984111aa205de9d28d2c80bb02cc02e8177082211046a58545174620b440c8593106e336c41788db006a134c1dc8d2d07f60b3c79a93d1096e1aa424393e9078e07862ac92fe82fb02cc6a6405d80ba07840be80b30b4507860598411088220dc66d8cfb006a02cc40b816d03065314687417782fa017621d805d015a02cc0694157904e4e6202ec0b300b200d402e817703c20f0426184c1098a483c01a804f00b202cc5cd815682ef013c6818baf078205ce26184c102af49c42bb405d8876) (ReplayFast.packedGroup 6 0x14a408184d11f0e1a1c053864f210d033e0588095212e013c0028605019e00c604a9097099a133c9a986050cd63de48c580310c59033e2a68557099a025411483ef00de499c9178b9315ee06e4067810319da328c4d380a5029e2a7a018c095212e02a43368605006110fe00280d4840708a41f794b115f5063e218860523de025484b84c709aa063c3a1865f20be16cc145869f072a1c849728772836b16b420e82030369107621885ad1ff20f7437e8bca881f02c404a909708620014302874309ae16cc15487210c5a1acc3b8851d170106de31681b70e4237f20dbc4310b6615a40db81b4806318ac390843123de37f444485b30ad208bc3318031017e04921c2cdfd212d08ce1f78afa83b3181433591ef06d2482c2bb41c988263e0421f41a3a742111a088c4171e52209c5eb91fa8163035c002c0b1018a068c0e481110162025c1db8091235200146f88eb31c5e3ad409981710086094c10980a30f3a1e543ea8f272196004c80e85768393068c08880051d6238bc8d48eb503923acc0c782731ec107261299484834700146a341118a4a001605880c5022202c404b81a301220edc6908dd71c66104c09991f90a8a48d441780050f72503a0d1ce3103b208cc690411788263df2088c0b1018a138c0d191a90162025c08883b71a9a103c08b41118222343c9078d4a834701dc2718d44823b37bc8818ea8822318141b68110822f084c7138f6103920a7c6a483f50b4d0446058809100be045c8d481111a9a3b0c2c98ebc8223024408886110426047402192cd04a61e743cd8797116e3f243f18f53105e0a948fc8ebb0a9605347d583f307ea397482384e103561aac1c28236823b024410986051a92352c2a58413095e111441a882d1f92209c22c4117812201dc6a292cd0f2e20bc8fc8fc11db102c627780b1156e034c04a83b7022e011c8928e8b1d6638bc6d58df104a2047472c40b1822e13bc8d4860501a602547788eb51c5e36ac75884ad0426068c6f880b11a823a2a058c137075e10747598549081e02c220ec13702de108429f82fd272d068e24e83bf1d163acc0a78251075e05e429f81a322761f2a18fc79b1ea640943ca8827029a05e4210841d269d0bf63e287c30f723ca48ed411789de034c04a80472352045c17e8ab7224a0edc6bf8da51b5e36c46c682510a8a05c4109925d0fda4e2217ed1a91b6236346d6821305fa35046d242fda5a23f2441a8fc0822f13bc0698095008e46a417e8ab7224a0edc08b8df71d223b0c58581350a8a34ac3e19388822f181404a8ef1076e011c8928ab7082e12b418f816f1fd620bc41687b91e52458c8fd800d04f2045c09a8e4c863f37d438985a885fb034c27791a905fa3af42a5831f19fa37da18fc54b235212741df8ec31d2205e40a78de7204a20cc97642fd89de034c30280951de212b402382fd093a52d40978feb105e1ee418f8df302de40da18fc4170a960c7a17ec4ef01a6181404a8ef1095a0bf4a8784171fd620bc41a882d0f723f2479485a902de476a2d4cdd70d8a37922d3cfed22c10bf61df85a9106e336c2d38e311c660bf471445a781a613bc30280951de210c42d345a9a5da47e475d45a7877e15342238835105a3f2479488270b4e1b1474745a7882e12b40bc91fb0a3209cc398866d225d164e021841322a113be27785248b17051c71f452580ee3a92277c0771b52034c6a080d3012a01dc27783b71cae3a24754827902f247ec3d390250a4913be03b8e571d123a9c2a68279075e053c0588def077e13bc75442fd8a960bf2290c549128d13be0bc9279216e47ea271c54d18e51276023944a88df11bc715823f1c4111be128823d1c9d115613c817925a50b6e10982da883b50642ea440f84e6063a1a8c6b30dc50ca61348634863b3bec33042c5847a4ad2059c46f1581024626283c080ef0244059926104ca2f7403b42318096025459d8b4100fa0e22059c231063a18140598f9b06ed08c618e80351ac202cc1188d13098a0f045968cfe846300d418e80b31ac22eac04880dd026208c415d8cfe82ab1cfc3b8409182aa0c7401a8351012213141df83c11b1e103c26283c119fe056c1df8dc31b1e0f14023944b1d160ae41d78147058a2a144d3849b15110b1616586c30e5a13f2048c0351c5e0f1401a841d063a0d4404883290589103e01a8c8b2252370a194c72f02be099c633822907fa0fac5338add047a04c46ee42c5878a00d420e831d06a2024406a832904223a2c128840f17ca2f8c162814704520fac53380a915b9103e1e28035083a0354745832900aa0844207803f078212b41dc8718881f377406e813b05724a1a194c3c109860ca47458b91171e326465982c5062a08a41fe81ef87d62bb2048c035077233fc6928c7b1756344c02a803f03de02446b1840f0f16259c698441d86a20c7401a86050b1602540238377224a3a2c0628d811b86367420cc54309390d9e8128e3e86a30d441df803506cd0f1e35f903f08f50d4605680d5063a00d42c58047224a3a2c1e3817922461e9c428855f08320d442f183f9261d0f1e01a831d0b16011c8928e8b0c0a02541bb8e451c1609441e3816f026a1e8c73887b91e92464a20cd3991bb9100e06c917486a30d446ec435b84ce369a1a8c11d1c450c7604d80d302aa0c741e084c5006a121c2a1884d1be1)) (q (ReplayFast.packedGroup 6 0x1245f0816b134e0ed4069833705a6088418581e7011611e404883210162155c0c68f8702461d4ca18865e824705ac95f813b0ee2196c3a34091800a034c218806503b216245f083311bfa0ad404881548227038c091873f037900c6336800501ae008c01880490b120b1c16c81d50d6e034c0b5833906620cca018c66d257e05ac55380d7000a034c1d4809702d64afc02480230b122f8430280310c56044c52881dd0692155c745854d156900c606b80230c0a034c0c7800502d64afc2c483390dc60b6419b9355012241fc55a80310a9a3a2a19bc0490b122f840e9833706650ce63bd83610ee50cde218806503b2026480f810a8667025c035859907810c1e00f938a828730041838142821702641c2402d934e3c4a011c023000a2f8421886050cda47bc11987210e2e3eec06b804900ca021404393a703da4a247c4869f005a042a198c66d000a2f8406b80490225008e0b5866d00450c8e5508a97065e2a32011c023046600145f080d7009202249dd81138862026480f8322804719b400280d700ca012404582332a660cc4439833326760b5416c8f77086218148f7872117c21c5c34f847901a6025c011918b20d6119c0488113091a06344e940238c0a008c2328ef08667001406b9533086218148f782330e422f8438b869f00920cc4528887303da00b40d98ef105521184199874d0ec21d7c371866505aa0a2c05f8ab30a122a2c2a68eb2866711e42ab8a3c86632f8421883238c0a47bc39087171bfa033ca2142338cda1fda10acbdb006d063e218818f270d05fe78390df064102463028557162a1d0c05f8090825304a4095817f0efe15ba0f7c181051107663699350837b0cc48318772836b1dec39f90628287263c0a1822a831f0e941d0866482873c644d9413b867a29ec5368a6e823729aca088abc8163181401682a8812310c432f83cf0a6d00c60188b1f16aa2d6419b8b5c80630e9ca738b1e800b024403b8ea5016202543028431212e00c41db84c1000a19ac2d687f902860762002c0b10062025484b84c30c0a4c9c002826702be1cbca2a80a7814e0cac05382d507263da41c140a787020dfc17f8f68800b02447458005014e329c058803104a218149938c9907fa08a404a9097059a21c40de40a781223a2c00280b100620ff41148605264e025484b82cd014e388c6ec855f062a06f2053c03117ba00fc0588095212e18140189327012200141fe84ad04763a2c6f88e5928fa06ac15c80dd027607143e8811a806302c46a080b1014e025484b8031083a01ac0da40318cd610c430285ad0ff2025484b84cb099a00c40a1c2e105be2c82053c0050122332c0538d410161029e0488e2f0122050c0488bc31d1600141fe8323014d050e19f8daa814f3acc758814f0a7e0ebc3e44091812201dc0a18e2c812300140a18077199201dc0a180a70162024401f8095076e013c204818f04222c6c6d44091828601dc71680b11a82050c0028077199210fc0028077014e050c114809107820b340f7821504663a241f58e57062a2bb2119c0a70122050c03b8dee83df0f040538091059a001403b814304523a747358e03062a08440f7414381620254053804f0c0a10c484b84c1028619ac8f783ad0aed050e05880a70c0a4c9c04a83b7028638cc9078dd6837b2b6c0548b168287001405880a70452050c0de860504ce057c04a9327076e08cc1098333241e3252119ccf1241e327a0dec0b1014e00140a18229012a181499383b7046602541db8605264e084c84b82cd0672094433681bc86733a3c9078c92846733146788c9f0d6232da0a1c0050162029c11481430c0a099ca2a856b02be4c9c04a83b7046608541998339241e376a19cc215007e08f48aa87d50f22330a199cdf51cba08f40988a6284673b0c9078df6836f094411e8e4c828702c40538005045219b40a182150465050e04a8605264e0edc7488ec31cbe1ac46fb40a7816235040a18077014e38b2018c031036e06d2018c095212e01ac018841c828702c46a08143087d063e0c78e68853b01441ba418fa5e636ea0a1c0b10782063c1df82cd098e025426a8077014e013c23780050c0a0ccc66c8b8d197e32c464b831502860a743358f790c5a1c84283429d84523374109829c866701dc0538ea7042201dc05880a7009e11bc0c78e890782131c04a84d5095a10e40028605066619ac8f78f790c5a1c1c0a783af0a96383a199c22907d62b74054814f14cd0a7653280a915b5063e03b80a7031e3a247548e570d6237ba0c7c077014e001466480a701620f0426684cf00ee013c23784ad087218140c7866b23de033c7bc904b0c5a1c1c7448211075e0a7476c85451fdd0a761d7814f0a96139442388491f92336c14e8de704e605b477b80a906f1063e05380b10782133c03b846f000a181411483eb1d1208441d78add15e619b444480a923c214345338ae906722bb2053c0b1014e0ccc027866d031d0cce05880a7012a425c1df806b083a013c191c66d081d06f656f8af1015229ac19c833306822bac57a8b0f05fe06f20dac095212e10c43028f990cd606d20dbc095212e133426784310c0a19ac8f78f79036d029e053843e819f3c1c86f8322814f013c06780a688b3181433688891591029e0588095212e01ac20e93530862001415983ef00de48bc5c9856708c2) (q (ReplayFast.packedGroup 6 0x3bfc2a581ea84030954415882f106a20b446d8fc9110236bc61b9535277907b61f185570a9a2db20f5d1351d09079e01a8ed91dc636ec0eec54b226a39a20ecc0f91d66076476281dd25c23a3c1d780351d5215347f58835106e3f2466d8ff283bb031466794cf1c65076607c8eb31d8a3aec0ec8e3303ba49b47ca8e8f04c23aec2a58557166e090c72e41dd809600d475480c5199e01ac2198ebb0a9602542d6855707ba39749258f090486293c1058037166e46c40e985ec83b30314a678cce81f303e475941d79ffe07567e488812a69073e1b7877a81f3035c01a8ea91a9646a407c4043808642420dac25b0bea0a042118bd91eba3d146708ef3222e0be432081f724d2015c1c882d083370a3c5a8419389320a7a0c7d2d51f2105fe2348173808242c20b4d4dd1e6505560a281491ad904f60a28d6d027a3472094c27b048205dc81a41238496464a085c15b098a4c6401580d501f73be40c080c106e103e69368ec701fe3972067c80d06ad00ce2ff8033259d02c613c8e8480ef0a3c5404033a51e190a011ca191429007620384c3098249c431640058162001400e857f0066025c302866b004601dc0ec80cf0e420772067c01d0066008c03b81d90cd6181421c91ef000a15fc2c280cf28a2145407c87210e2e1d9c3b0869f2002048c1e040f9803a0014011807703b200cc93085850a2a19ac3028439019e51448f78409249e47cc1da89a7110e478418590c30aae116478394030186035c0c68db70251033e00e8033004601dc0ec866b0c0a10e48f78409000a15fc2c280b10e421c5c34f815500be08942ab80cf0e9a500c58680c3010e439408583c0819f0074019802300ee07643358605087247bc204800502aa08942c28557009202c4390857f0e2e1a7c28a80cf111201a493084d7225e1de437085d71dd2081407d947901f23eec0b5933915662a2c284854d1da102c6002801d0c0a19ac0584155803a001493080d682871c040bf41258a920d3a00cc0930031046e1248334822710bc9f8408f8b021222008c08f0021034612b88b6817b0bcc1c3407d85ea54fa019c01d000a4984069401d800a19b405e80d100ee008c1f381d902e601f43b087290cda0014315801d03ce221c0198eaa817b01dc01181d902e601f43a987290cda001430284391112414c32f8201017a012460883b4817b008c03b81d902e601f43a986050cda10e4829876107d6050c755407d800a044c03b802303b219b4302843902e61ca403e80bd0e2e033ca5f818f0e4e0f9c59881d71d1205ac95f8322817b01f405e8125000a19b43028077004607640b98729297e1c9c755804914ba080408d81ea824b01dc011866d00fa02f41f581d482270014336807d01a31814a5f80d2817b01f403b802303b205cc394866d000a18143a680bd0092034421c865f04021adc0f640d1800a01f405e804900ee008c0ec81730e9a19b439083050dc607b416b82d50402176205ec077004607640b9874d0ebe1814002866d00fa52fc39487270e0e034421c888920be197c897818f045e16ec13981550d6e15bc1e083eb017a20ec0b4887315262a1c1978a9a817b09cc10b9441017e04940978ea5017a33647af8d54817b11f4754407d80ee008c0ec81730e521c9c3368707000a181414d8193012a426409781b50336088411180bd01aa01f408981ce817b426404a866d0c0a10e43318113017a073a089c5810cda044c0b242218bc206d600280230cda01dc0ec8173003a18ac39481b504420f9c019422398a6316423e8c56844300140c98077004607640b9866d0e4e181414d9099025e1c1c11041b580461814336807703b205cc3a6905307fe001438b86cd24e20a6c31587210e521c9c35b8307036a1b8a0c9c02307ce01dc01181d902e619b4394862b032500ce01982d70445050e0a18b6e844706cc84142219da63b8423e8eda842f3b4c7708d5926863b6a0ecc04f18a105ce0b9843500461814336874320a618b20dec605012a0aa20b9c6050cda05cc316411ba84e4afc08d8eaa82e700140de8049241a19b401186050b0216240e98173012e10e402f82bb078200dc8f781d920a5079e1718399072a0c720b9c00502e648320ecc6fd1bfa119426841bd837a48320eacb6f1d5506f6002826501ad06d616c849b09cd064e598818f831e34fc1208e4e831f08fc12b8d2e82ab3a7469f8f5f197d008e002802302aa2f0c33584310c0a16b43fc8ff923de16147cc8be10ea21d343a99403036a088c0f4849121650556011866b0c0a0014058c5850c59008e01180b11f3a0eda058c005016201240118ab702aa0b8416e82df009e0ea480f8c6317c62f44a908193051642fa0b9c26501a505567ce8431016201940ec8005004618140b98ef0816300140588b4101ad02c6011800517c210c4302815501623e7438e40b1800a008c30280b1220a035a058c00502aa2f842c48e9b0161055617384310c0a0bac9a9828b240902c684b83c1016104ee09d8daf02de37d209dc17902e235fa091c4610217117451e40b1812a034a048cb9f1d85008e002802304c631b2011c023000a0244a638095212e09942188216812300140488589004642645f0823101aa4d4c08581648123008c002826500631814336862e804719b40188605086251448008005004616243fa80d700ca) (ReplayFast.packedGroup 6 0xc06880f902f6543411d81f1031604ec0888aa9051e2b3a088c1e507fe101c2568541006a104c2218379105a46a4088834083e3543411d84c503ca2aa4147894902be104c3959313284214e4221882f106a20b47e488811e520a841d381f102da436405b8b4d1b32143c6da41f1a6d63be41cf80e30d6a1dca0f2c0950826150401a844306f220bc8d48ef111b617cc30b9207226a387c78e8e5e82f70d0c0bd818b027609ac565417b81a6011c360800281a307c46d580c501a203e400181e502f507d60d892fe83cb351c72c825b03ca3e5c6f841e584b605740a28f7b1dde29e43cd856b204a38fc0b689e926d23be404283630add05ee6a3825b1d16052c0abc0a10f3640941a740d183e236ac0628e2f04aa03e400181f11b56309c61584d31a8e0234966879d0f2a1944440815701a20cb40bd91a907c63ae45c9841f0bea438c8ef85970af215c431e873325fe0eeca0a41579c5e351c07c800303e236ac966879b204a1e543ce87e30ca2309c61584d31d4a034419681571be213140a281e51d7210e471f816d24b639620f2c3b9011a09549f985fd21c6477c0e0c4b728fd05ee7178eb50b1e15d4154808514a5034671782711a8e3a2c0a583af259a1e744098fc90ca209546138c2b25c60344595827303ea08845948acb1d7205ec0ba817121c64f3c0e081e484433a2c9b082ff163907c600180f906720c8c11092e11d1610840f88e58867305e4717825521e60d5c8d483391d710d5e717825502f2108475a8213227e09e472c434f8a864fa20f0c54503c101762a1805c81ef4c1407b87a285fb0d9c3d3405d884212ec09a805c85eb08945ea4201828e277a02ec2fd2711000e07c80031d7e3adc29e805d04010bce97e8ec880bb3afc75b841305e636cc062805d1a9d0bce01a8ead1d7e14f420984af02f207847668431088620b41a794da85d72e7c75f42c5858a39820f0c0e9088d072e0008f4480232c040448b6a800703e417981cb0826000c6198c2f2a2247e441788351062236c7e488811eea396c89a925927a236b435480c5199a142c75e80112a024d949e784b9096e0782008c4132a2249648fc882f11b64f4435480351d4e30bc76085ad0aae2de44d7924b223a0fec25b8bec8007072c17980f906ae12bc29e8413088a20bc1c38011070a000c1758445105a20bc01a84af0a7a104c88e8e57086601ac17a8e630b5a155c1ee89ad0902473c21e85f325ed000e2098445105e3e544188f75095e000c1308391048624cc88e4391995e142c72f4003888a20c47ba882f095e104c7268cbd1d2217ec88e821900064bea1c3c445105e12bc2098011018a0e1646d8d99048644745c1893304c236921bccda9226a395a1abc0f9095e072c29e841305e60d5c222882f0aae26bc88e8caf06eb533c70f42f5895e14f42ab82f486c3533c71c435786ae12bc2098035088a20bc00880c51b3236a4a80833e86af12bc2098011018a0d02008c445105a00d4257853d082644d40088e571cc605e4a6d8431069f17cc088433d8452163c19e43418b1e366490389b910010cfe06291a91b690cf665282a919a10cd621893c083970bcc07c8335039639641218eb10a7e155c14d8e8b04c24b1a0e5c33d066a332c75880f91c5e0cbc1088e59012617ec0e58ea5067e020475c433f80d610e42d683dd0902141441f878e8397332c01f92f90f12072a19ec33519963ac407c8dab00a2405c72c432f8452163c197433585e603e426c8eb1095e10840bc83351cb10ce68368e58866f0f8c5d6928921ce0f0a19ad01104f21e8c05b43318ef60e643b84321806a3512095c46108c604aa179c32101f20cc46a48445105e14f420982f31a590cce499893122b90bce25782f286630c8407c93430826544416342f985f20042191c3231a8d0cbe75a82a91c5d0c8e2108f331cb10c8607c8d47173e3ac218ed2e109f10c161408b46801352c49254003800600248e742f999c2144488b42018aae080217ac9ad135e478a179d11d05d7155c4d742e7842615d4a5d42d188260b1e28f8442856b4fa402090650f89041e10c81071815064e10c8192855315d490a429b875e37a2145c14713b508be7a481ab0032100c8df4223895e16720c8c1911f4d088611d82592a1a3a2a045d2030386022a100c10f149d07b67998e5c81f33b1407c81ed1d863acc97e8cce83db07b475980c503ad06260c48dae83e30ebc2fd827903e21f3400794330fd106b68f481ac83db3acc8c18d4a83cf096c109919883b3096474741d79b5e4bc472e41d5906a075c41640f981f23acc0ec81e703da07546e68417040233cc028918119e508066e691a91e0a0a041f180470a9a080472492e1044a3a3c5ea83af168e4aa45b042019b9a3c141408201042e3a3a100d03b0476080210bd2e30fda4fa2100cdcd1e0a0a040af8e83051e4b3c8368a811eae065481941d59d6607b40f381d901f2035411091a907c6080410b82230502075497082251d1e1f343f487e711b620e48718eeb2815075620b8bfb1ffe110441a81d51059088e9788e84842f46a4110820107c6364c10b92e1044a15342b58e8f16da17c41d7876d16c10806763854d0401088611d82592a1a3a3a10bd46f1b9d07b60ec8eb3006a3b8c6dd803525e239a20f3c1d901aa3acc0ec81ed03cd0816140940a83d7)))) (q (q (ReplayFast.packedGroup 6 0xd6c1de8ecd089601ac9a9804f0afe16b419a924b09021234105854d09521b542f68587081f1a7c3a4840e877b0d6c8158e6100d610cc14e84151fd620d44188fc9110220f49e793651d26165c97083dd077a3afa1add02b053a0d6c21d8005087e4bf4765443f8876001484c812f04ca16147f5854d106e336c0d383af18ba3a521adc04f053a40ac1ad843f0bfe09ec20a9099025e01ac219804b012a3fac4178835105a20dc7a48881104e336c9b2859707ba1204784803703523d6411f846325c2056c7478e651bc9118e20a854d173a3aec746937117fa37ca1adc43f082a10ec1ad843f082a0994035843326a63fac41a888126ca165c1ee848d1b3510fe84c8265025e10fc97e8e5e887f16147f5854d106e336c0d383af18ba39321add19b106a22049b285970b190a761ad846b053a10ec002843e853b102c108843b000a36d4731841705390d6e004804f20560d6ca678e3686b7118c21d800508ce387c71c8e330a82111c41a8fc90cee1e4c718835b279e38a2233c463042210ec002837501020e1492444638876533c3c983ad1c61116e96f8bda88b300f483b443f9b1a2b6471c44318b5a10c481391ed092d100e21a8402887b009478483a59f120cd41f7435ba5c2057c133872f06b618d462d86070d7e0e942c843ad8e4e01ac2198097000a44e421e815b0cee0fbc0528026874b01ac2199353012e0eb422d83a4887b1c9c9a9863b2272490c30380a90c6a0f9c35f8590883f4e340ce441d875e4f2208cc6c70d92191208ac31502de04643d19163001e003408a8236881f10d424685ad1ce9100e3a186710cbd04de2fd813687f705b40e443f7806a3322124c313225508be124822e87cf10cc0358097075a12341d2d3f5245d034636980d0826f04dc25a824d07490f6e7848497099a049a1ebcffb0ded0f0e2ff893c877b120432c43a9882614f499043a58b3e0c54a7c439f94fa2c421ccd3bf050221d405787cc872b19c4001439384e6165c91f402384de008a1c8c1111f19045e2098116870f1f8c6b343858a823b1a1b1c59726ca34b21abc25b0222027a1a7c42f251104463ce81110f290d06109915e867b095c46680a08673095c02081510e790cce140881e865f09e41408e7e8647168c67d4215a85e52a2013c3d7004e0852135cf07202506d61e7865e82f73ca488b4117882e516a07dc281084617fc1208177113e1e8c0e540f9a2660282068c6d107b5000e07c800301a2045c0da8eb725c238dc73080351d5a104c0bd823d018a36cc0bc827920da44fc766821301f506d607c800301a23adc74981b51bf21ac473041b59d6e045c0ad8e93075e104c730823f08aa36cc06292330af505eea678cd2822f3adc6a7927f022d03ee8d48ec881a3000c07c80d102f603540da80fb25c20cb401a841309a609ac2a291f9105e20d441688db1e922204413832306ea17ec12182ab24b24f44354832f27c64d2c36386e7077a0eec97f432fa99e375a191d2e1192a332419e9371086601ac24083dd0b2e16b4657936519a909ae39592e1006a104c04a84c526f650849898539088620bc7a4826b062210cc1b485f306ea090c01a8311082614e42218831107a20d4440846923ba15ac925820b042252c425586d50bda165c2d693651c710c46a678e2c84d732bc6648ca5067a4b3c219925b19aa43649e040fb81a206d407c80d501f600d42a291f9105e20d441b87b91f92336c13593db241e3792168c25904863932135ce571bde4f7c74440fb836a05ec068800301f20354168815b098a00d404a854523f220bc41a883711b63f2466d80fb009602ac11d826b08660bfc1b4924b0be6082c8ee8fcd0ad611a49ed8e4d0d963a52135d3e91d1103ee0ad84c504d602ac00f80fa85ff1314219815b26f607bc1b88f0927c248ba168c035197a33242a282c7a3f209c641a88371f92336c9ed41b581f2000c068817b01aa332c0da92e1065e09c472c92e11c5e0844040835d1d7209cc16391291d490b1e21c806b0b5a3e1c1ee8661074a4e42138d2e11c5e00fc395937b28424c4c72c8f431d4a10cc108808106ba3ae413985ad1f0e43641ee41b59d1606d46f884191cb106d674583af02b63a2c0a389e91b722a820bdc0d101ad04467e488811e5206d2068c17b018a0344001817b02224b8407c822188261504221883719b64fa40f2cda5226a39320d8c15b098a0fdc8c4417b8222034407c8413000605ec2a08443105e1ee40f281b10442440c68742218826110c417879704b6289405041b188261504221882f1e92236c19684d302ba0b445d38ba31a5a49649e886a90442354426f801703620b1a110c6a90ad600d46a2843317462e9c110805f009e134c8d481ef1a9a15b413882c7010e2382163c41307f64c0488e427180da28dc3bf831116dd08869a98c2483cb0b440e0ccfb226a34b20bdc0d101f2034c02f888b08261504221882f106a20dc3cb8fc919b600d40bd84331ef634f43e681471fc5044608880c501a2000c07c81e5065a097420984d304da24c4499854523f220bc41688db04420b1c5d38ba31a42354419994ed277a17f40e04221806a0b1c6a28d2d2352484492c41e588260794a388541088648d40f8c83709ba34f20f2c4130a82110c417879703ca051c69e41e5904a31bc714417b9a8a2094744411181a6) (ReplayFast.packedGroup 6 0x9c44138cd500f6120419a8cd1035a32ba03dcf49002a104c2578009075205b46578f87223a09cca7f40698876035c00483c504e233540358b871716005421d83a501ea0fd403d8ca5195e090c2318cbd04c201a203dc009030e33442238dff00f5061e00a8255001216b46578447105e3d2416040f5887601ac00483c504e233541d28b87171600542218f95105e20d465e88db1e923f2423f80f5194a0984657824300d301a42c683ef165e2cc429194a680d3124c0c3927700d207a420782ee81eb002400a825501ea33442d68caf0bf60b0681782731e3509c600481af882a20ac417883511b63d247e48881035e32ba101cf2905f106be00a824304f649649679365053e170c0d741ad802a11144178f4911b612bc29e84130bf63cd49e882cf0aba15b43848017077644541ac827304ee22c47c391a707f503d600a82550aea084c03d85c9053e17cc1c9407b89e20052004d02b01ea00d400a86110876002475583eb0432080c3c98ea725c23a2403d81ac84073aac3088e2d04521682004c0090d5d03fe01e87b30a09002697e80f500123a441388014801303d407f8ebd25c200220edc25908cd03fe03580ff08760e942408fc1058220c207fc0ff01ea00d47558eaf04320bca07fc6af01fe076c970804b037610ec00a861101ea19fc1f79383172618ec2b1846b1dea3f420edc43b002a184407a867f040503fe92580f501fe1e4c0dd8035002a08647818415233620bc41a88db1e9222040d78e7a81ff002407ad02b0d5e03d400a861108760e5401a831b03b63abc07f92e108dd076e07a926d0636076c0dd92e1058e03d42df8035002a11044178835106e236c7a48fc91102336c0d78e5d1c9a15049ed42c7802a3b1c1c282c71d290b0641e865881eb40ac07a86ae83b716fc1ba831106c103d607a81db0b7e013c1ae81bb25c211ac089d35300d6025425f842f06d216b40c3857f00d2135419a811305de1234767858705821b7c3258f87015249d4883446b802a15347f5882f106a20dc46d8f491f92220466d846b27b63932235c015006a4f6c2358e9486bb00540ed80f5097e10bc2df848506c20dd4121806b066a12342409277012a0da430585ad009e4d4c23e821106ba09cc7c392750a56441c330810f0152179c4fe447d812a12fc2178369002a15347f5882f106a20c441b88db1f9220f466d93d1094e11f4383846902be5172242c31106e911f600a93db1c510c4601a80150486020413d8feb24962fa4188946e81eb03d400a847d0ba248a423ec7931b59107646d8f49110206ba07ac1db002a01ac9a9804f063616b46448187066a044c07a806903d20bbc207841d1d1a09c62a68271088d119e7ca8463829e1eda20ec01505a216b42a68fc1105e20d441b88db1f92336c231841d1c99118e79a856b0ce24f4a207c57f091a098499982c10bb6103a07ac31b08c6084401f801503b601ac19a848d1912061c2d68637085e0dd41ae87d704e63e1c20292750a5619a4330860d0bce1794195854d160a2bbc5818b070de203d498344638f2638c218dc5bf006a005418d81bb08c610543c9854d088e20bc41a88db1e9222040d78e5a88c71e4c760431b86c2533c718846706e9076e18d803503b6118c6ae8415002a1104697948f105e09ec977446784f600541218415006a3f04a3793a317d20c46417820d0622236c35493d08637118c2df803508ce3abc18d8415006a00540dd92e11d12395c9e787e90fce236c7a48839035d11be01a8e89075e005490e943704f6395a235c415035f3cd49e886a909be06bc9b2446788c616fc01a8ea71d5e0c6c0dd80350a963034417883511b63d244408e57082a00d400a925904f64f4488a93650e1606be0d7831088c700d423180151cae3fac41788db0dea4f42231c0350f263a9a188d5310b4903fe01a8310802b00d400a80ff19910a769e787ed26e503fe07f8035002a3ab207fc035002a10ec0028eaf205603fc00a8035053a38b4025826525c24b7c7448def279a395a14ec035053903fe01a80150876001407f87931dbd0eb6234917e81ff03fc00a919b006a20c47ba850b1d5503fe01a80151d4e0eb407f80150b0a099420a803522c220d47e48e57279e317474443ad802a00d418dc29d1c5903fe21d8005006a005407f8edf207a357207fc015006a03fc3c98d5481ff105401a80ff207a399a14ec0811cad09fe2658368802b005435740fb847a0c048cd409381f632ba00ac29d002a334a019c1ab047a241a00ac43b000a40ac14e8cd5002a32bc13d84630876001466a8caf04f6105465292cf047a00cc3f18f570e6220d43f38727053e0a842238213074e14e466886770eed005614e804f205609fc667843b000a335420a8ccd075a42640978caf088a474423e809304f617fc41788350d56473c3dc8f491f92220400b8015279e121411c90cd0e6a0c6a1d6cccd04fe333c21d800519aa329465792cf0fc64cf213fc43b000a335413f8ccd195e09ec1d68463a1324b840ad8cbd087f4dbc64a43ad887609fc1d68ccc84ff10ec0028cd5082a4584417883520523f2413f8ca5009632bc9e78cbd28961bdc64a427f8876001466a841504fe45821dec21908b10d6e3a18b430cc2101c1e7904285e748c48cd429d8d5e0d6c14e844b0876000a14ec35b05e63fac418883d053a)) (q (ReplayFast.packedGroup 6 0x4fa4749815908e20524556401180161534008831d1d7d00460058009155e105c00580091c6e00d4756806500223b241f191a91d9a0784762842f07b2165c5cc8e608023002c7f58213106a3f24162400ba306002408980110382002c06f91a9018a045c6d78d990bf6090c8fc91dd105e236c9e886a9067e090c2fd882f1e920aac46d93d1106a22047e4950109be4f3ca1184af097212dc0fa40df8382044c06f400b8022002c08981c1015a00d40e4812503a215140bc91f9105a3ca40c491fa83a300240e891a903d5049697881e11cf20494a618e8f17fa377a0e8c03503ba3b620e4c00b022600240e0801125c207240e8854502f247e489a883719b607548d490031ca907562a28179006a400c88541d1a5c200d40048e8f04b20b3c73491a91d0907260e0800b25c2105c089828103c23a3c12c83af0f9a0b3c96987e91f9205bc46d8835277a110c38385390236377a005c00b038200440e4803500120cfc17f41c9822607040058009039247e44178f490c92140c00441c98e060022005c00b002205e48fc882d1e5247ec01a8545015a06260048aa923520de208dc4c503f5002e08981c10022046c20b80ad001238cc61b8255006a3aa48d483e31d8e002c10293bd0b2e1c1c94483ff03123aec0ea91608313057c99581888237044c74783430235070600881130012352c20991f9006a20d44168d45110246a41f18d51040633ec1b18b9282370b3c72e40df801200d47548545006a03141bc40118226002400880c501be075c2a681c1088620bc81491c30621037e00480c501be4b8411081d681bf002406280de81e31f3c17340df81be15048fc882f0f9e42542a084130606539489a800f00020b9c70f40df9c663b0c7f5882f11b6074472e40118876044c6a68ba71746352c2a68feb082620bc418902911b61e3441e80df1a92155c0928011037634b42fd828324b100460048d4d0b1e348490882130021037e01a8d451a9a3fac4168827106a3f244178f490f1a236c0898d4b082615345d18ba709a6037c191811b065a076c31b951b1a5a49649e8856d0ae6104c92c856b0bf6002402481c9053e444411a820b01e21bb423692fe8393104c13982771f0e47f40b6851b0392120c25c92fe83cb05749078d0e83b710ec08980038cfe000a06fcd4d1fd620d423f8fc9105e236c5d18ba71a420974908821309e24b4430d85cd07f217dc2fc86d725fe11b424180de8383104c20b8dae824b152c0ed41138226070400480c5063600242a38447105e236c418883d106a3f243c6805f07ae343c20282732a3634b4a3094a105420a7c70693d101de0d5409241c182260c6c0e0800903ca0cd423c8159029211c419043358a8e0cd41eb8d7e866b151ca6190c483cb151c223882f2052236c7ef81e48383151c0e04321954a021c4f1431b8012352406283118ba236b2181cd8d24ae36620f8cd490a8e5184a508125254a03bc8e9921f08ae1e142454113822607c401a809506ee17cc00483032a1a4b8411d80c5062236a48d492072042185a188c03500120c448d4854d226a397c20b92f10882387c41788db09e10c462a683788607002418180c505f10c0e9788e4d0a9a0d148fb42ff818a36a2167c279059d07c60898009006a3514032854d088e20bc41b8f4919b6546c69685fb226a33ec08d81f1049310140ae818304924da20f8cd0f22d6531208dc54d03e2111a089c11302360bfa167c7cd059e1f9a17fc009018a36d42a68976835f1f3489b87e68237046c9708009018a06bc6d2854d088e20d4179cfc915521f320d7c11b035e10bc14082ff25c20b420d7c03502364b8490e82f2823700240d7950d02be08ec06280351552046c21782ff0d4a363217fc415001208142cb928907c651bc97893a30b86397a08dce2d06f2395c6d4853902361c1c8de41fb82b613ea0d7c00903f606bc21780c507c64a242cb8343040a0be623b8da4840b105414082051106220405787ab106a0a8488b8199088506be01a81af05e700d460f8009018a15346d481d5088d07ee00480c5068607ec903946e83f70a0420a919b28de4e8c5f488350b863f243e68e90822707ec0dd8321078a044c2df854d1aa2111c20a882f106a10746964113822635420fdc32105e607ec6a842f38a9a3544908825d29d9044e2a68d4d022634b20fdc415085e00241f192890b2e07ec69042cf9e523d5ca04921a858f3abc02d8db48583120495240b3816622ca141d3d10aba15b4384814908e23a5c09280ef09621a1490f40b5850602d2138c00703d3004c51341af84aa096471541ad818a0022089c447106a220420a827b26ca090c92c85c3034503d61818a2680d34584417882d00671e3479491951e8900561098032801300241fb800900d2321c313801480d340ac00480150226333c8fc882f11b601a465280f5087606b466881d1195d06b6308839480d300240898ccf01ea01a421d92e1195e32f435882ff1929044e2a68447002a00240348caf048601ac31d85f3105e20dc7a48cdb0226329481782731f0e10142e04113801201a407a854d0c762e1c21d81130b1a0fbc323855116d9061e105856e81eb153400483c5035e335203dcca525c232f2034c009199a151c0048ccd001200540348c87226a32ba034c009078a2e145c4806b00d2333c222882f105a) (q (ReplayFast.packedGroup 6 0x351202bc057019904560b78d1680b704d408a405781a633ec02b83e5287a015c02d83e5064e19e49d58281084618dc20086790aaa1c9c5ca823b03ca355c0bc854315ae4b4c5a882f7075e51ac69f41e59e2e3c943d383a710a21ddc3988d4b02f2150ca41405b80ae016c1f2943c80b7015c1f2805b03b710a4193405b83ca016c6ad81d71ae1016e6a282550bea0a0402d855b1e4a416c1d387311a7a1cac0ed41e59a46075c693405780ae33ea01ac21304aa00d4000926280af079421180571c6a35649458597173234da02bc0571a4100d6109828104aa00d20f2d0fd057e38d20f0c54f237907767d98d6483b719f4a2241d7a8563bca0eac5f50502016c779905b0f4a1cc440d92230a590026004855883a300241fe41cf801251f20e4c009286907060048e8a837f002466541b98012309a0dbc009185506b60048eb683470024752419780123ac20c4c0091d6506160048eb482f700246d54125801230b208bc0091d71044e0048ce8821700246f840fb80123772078c0091c2103a60048dd881cb002470540e38012396206fc0091ce503460048e2e811300246a340438012371a01ad263053e003c07887e8802310bc25f83688017353c1998cfa8013460c01a80110112010c21d800b000a00246a8833f1d5d013e2c284a080231534223882f213a002406880c501c6002406880c5009e153400480d1082a02240058d4b006a35141f18433175a2e4c24085971a5a09ec9b2801110fa220c02482f510a202bc526937101be4c8c687404f801600240688097082a02240278437018a123c5d48d2d04f600d46a283e3175a0f9c5c9848d0b2e00449b28049044a220c05780df04c6497a068c415008633ec0728dad22c220bc41a87b91f9203ec06880e881f71054021800922c220d44408089006a36a41f18065085e0f642cb93651b31039602180090016153402391251b4a0ebc14e8d988113460c04480430876002c00280091b6a03146a840d18012002c021849d1afe04ec8204089a3061054021800b0012022407281ad1b5a3fac41a8fc901a206b402180e99b4a4f3c6cc40e58112038e01a854d001210540218d4919f63fac6a2805f106a20c42198881107a34b49b2859705820f72068c49d063235fa044c043001600240688049011244940d682f88113034401a800b001210540218cfb175215347f58d4500be20d441684331f92220441380df1a5a4d942cb8b9307ba12040448d4b1e1207949b88d0f098a4c8ca3590d9024d022600582630866025c0048049009e123c24692710112497a06fc6291a790346004800b01a2011c89280c5008636c46c682db1b4903466908d4d00af00546964043a61a037c005804300ae00240248417087600140688feb0a9a20b441b8f2919b602dc0b78dfb2896144a06fc43b00ae002c0028d5081a302b421d800b000a2aa202bc00b015a10ec02b8417000a2aa48fb814501a1015e06f8feb00ae02b421d800b000a2aa42a68417001220bc416878d1e52486c05b8001001a05bc071849d144e37ca071c83719b620bc3c68a2727d23a3202bc035008606ec20b80e90a9a3fac6a494a10a02518441788312996174c3c6883d00ae07c206fc0df0b5e002402180492a1a4b7c2a68447106e05ec66d816f27d2379206fc043001608ec1328feb060234b2068c82f105a1e5c7948f630139022e39481ce80d329645624043a61a010c0348417015a10ec005800500123b046a88e39298645840238dfb106a512c7e48e9515524b8a021c08b00d210ec0058005008638e2045c069015a002c21d80050012354471c8aa90a9a011c89282171d2901a6034808b01bd01a604580d100d2153420b844301ca078472e406981160344071810b0012019421784170a9a03ec1f183d90b2e2e640348e5a81f70024023800b022e530c07d81131bb6512c0db41179d7a005472d4113850203ec0d182131cbd042e01a84171d4e395c8b080e5847a0c02071c0fb1a59034620b800b001234847188047298645846eb883528963f24206408ba61a02b408b81250216022c0748009066e10041ff843b00160014554828f008e02541f180650cee1c9c5ca82c90b0615f405484fd01a23d9423d909301c606e401b40d18276062c567408b801201941f180d10016105c056804f0876001425f842f051e2aa45d683d9092612342cb85ab21ce004404a8047224a0da41d180370e5a116c0729375047618840ad808b25222cf45a98a8106a63932008c4110021042e089854d015a10ec0058005001203a40239125088e20bc41a8f491f92042c11d8ff515524b8c726410b801600240239125015a10ec085813b02f705ec41640e99fd603a46a54113824a1534056843b001600141478aa9030a044c7f5418580160024032842f097e02541b48047224a10ec002855103622d44013861d0c4202245a78b13037e2b8a092c035001600246a28047224a153414082171d11045e6908feb001600240239125030a38a2089c82d1e5220bc7a48d2d0bfe0a140d5833b032e08e469e816d02de0c4c687815d2365037e20b80df0786044c8dd8e5a81bf38c406f91ba8227105c06f83c30a8e396a06fc5471c61004621d800b000a348469692911aa1002e00592ad00160024557854d082e110c005883719b60044a618df909a6002c2a6844b08f2) (ReplayFast.packedGroup 6 0x4b84065815b01c9024e005802701964b14013800b006a134c04d80ad01a64b8400a8cd3197a156ca1f8cc8806b002c01392c5019611e40878ccd050a11c414e4029999a0b04667400b804e18dc056800b05020334014828f0cf649340438a20805302b4013800b006a00a4049814503360334020842301ea3b0c87e8ea92516165c72e8241238a4d9207ac1451cba2d147969324812700d40058027258a5284666819b1d76024c0fe80af87c24932049c3e5249901961f291a080b72aa405b4035804e18dc05684d30a9211e41408471051e2d242288b4a8017009c96280ad0016134c01481f1028a066c01a844b1d8a4eac1f283e103f500d60a280410502108c12d8f8d18be02bc3cc800d02321ec407582a70721002e05694a1001600a46198c2f07223afa005c281004e4b142118637015a1524049819b08e2251c07a8d4f1a1e016c04c800b006a4a2c03280490b2e1654a00803710f2220c06c878d0f56072c51340f5808246e43ca87991e521ec407a405b8502108c05685f502220e646a58d3d00b64d147a2905b0f461e9c3989029204a13a40d38707074e154c33e877680b72e949459309092612342cb85b10b56500443e9025034e0e9c2a981f480670f941934027a58a108c05681bf004e06b4855809b008e00cc0cb80d3224a426407181c102b617fc11f805a806742ac01381ad258a06fc2a48947021612740e093e90f8a00cc3e14027836e06e4056839101120b240cb80150592065c0dc81b7072202242fa8281258a06fc2118637015a009c970828f05a207041d781db00b50b260dc81b7072202241408637015a134c2a4814908e2251c1cc8479021607040ac9118858b152413542c188e2052485d829380024c4212ed39d05260b947d040af90f2220c4408797015e47048a080a08223096c0884093812631da01ac25d0222348401a8d4c82230a042118fd90f3a1e544408f290232500477981110b2e4a2c60f427f885209fa15fc28f143d0aae14e8a3e854705147e2817906ce1e6a14ec44d14650a562a48276850f152463c42858a9211e408794ee850713342679271231509de087826b84d628dc2268a4e84d7113ca12425593c211344f342398aa6333a06fc0df1c6907c602081f0801735140058d4c8443090c071413f800a0e52091c13f024506f610281bc842f06bc8974215850e0012102c66f0009080e21b829483fb3af487e8ea683f73b2487e8eac83eb19f410a41f1970a2e241ab8cd283d738b487a8e32835f10ac002419593d2113c4f040d3805206bc06981f5180e043c0fa863703d60a3c140815b195e08f40f88a0d13b205b40ca936b06be286a0f5c10f02b607ac1458cbc83e3056c83681f104760c4c96f801f22e507d69628ca481a706bc0fa80d3180e043c140815f0c6e32540b7813113a60bdc4ec40d381a632920fac1f5180e039665e80e5192907d671480e51bad07c621185ff050a06ac79180b683d70b2c35e86c326e9016e085805b01c506be0658015008e009c0d741db82b6051c4ec839f26f23c4a034c32d02de04d40349075073d06be21180d1035a038c89285ff047a070483685e300b605b40bc81a302164dac0c4842f04d5009e21180d101c609545cc92850b2e41b40d1817907c60d3c0c44015802a009c6d8802702f64b8406581af2132056c0ed41e59442113c50e41afa5c206bc7498da319220ebc13d82190a16337c15141af8c6e06ba0edcda51b324f346bf41af9552321c168819280ef086407f4027804e01dc9708cd11d22402c1d787a91f924ee472f40e5875e05bc09a81ea80ef009c970807702b6426431b8aa9077a32f466981af195d01de9708077213204bc1de8c95197a05bc1d781ea80ef4b842118281077a325465e81db19a5009e065818503ca01dc84c826502b604bc03292e103820ebc140804b012a18dc0f5817902de0394217828f01f6009c11f8a95141907ae3ef911680ef18dc33f828125c2070431b814703d6056c03b41eb835a0ebc140842304b24b4c0b7810a83cb43f40d141db84b205bc98b41d58a8652b200ac637002a07940ea8e35191e08440ed850483ab079406a822903d6084c0ea41eb83ca03541148c832962075608781d483cb032c0bd41db8d061e2a00ac01503b638d46038cd083b708a431b81db0502084c087828f13fd076e65294b108b1005606580150309037e96780de802b034400a80e283ab28242278a00833705e417e94fc81a743b46eb40298052352202bcba11ad100a60698057019a33ec0cd83e5005218dc1478679060900a60cd81d5251616ac02482f52612109c1f28637050200a4435869509820a3c307836901323cbc0f240298b56165c213854f00520a042118637002217cc32088830f56445c0b6948b203507560cd83e503a9075e2aa946683ab076c6a281d71a95066e67d80490c6e066c984928b0b2a0a3c0ea810301323cbc14081e5920204560bc811483ab0f8421383d5251618dc01481e48337075431b81f10cf607ac6ab82810a8615540cd41f183aa18dc214854f051e19ec2298087050228820eac0490c6e0754213930925160f841ea80290b2a079408140298c6e00a4140893e83cb12fc34883c9294a0b5c17181fd273a3ba20eac1f1097e10a42a781e503a907c66a281eba1fa075c6b741d59aea07546ac41e5a1fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0138ecd001602140138d51043e02b40a28e9501420bcc3ce408583aa02140aa8191004e002c04980cb058a03d2049c19103aa0214049815483bb05240988e1482d3032c0c84155804e02c600580ad016104f623c81db13c502c609e8163019a11e40ed8320810b009c0ea80850322002c056847903b60afc1558549065d0216005802703220754058810f015a09740aa8479010a077400581db03e2154c0b441dd8a923b020b4cb4905322bfa0aac3091e2603841a640b183aa0644013815502b22ff4065810f015a0a3c005816902920b0405889d882d333bc73f92f31c8d055601381d50016055400581dd03b605a414990bc82d3002c7828d731dfe05a474241f196c611445b241dd8a86152477f41db88e23b020eac19103aa057c0fd81db032207540af80cb021e009c056818b00161cac2aa84ff03e211a470c8f9319e9066e005819b1ae50756013800b1d9a076c0c88027001607740ea823704b63f14020879d0f321f8c3d8824702de223c85883f908d245f2123c04104b6002c39590d508d203b400991131bc508de01381ff801635420eac00b004e07540f6c2a31d8d075600581dd1a3a07546b941eb82de05e470c41dd828a04c468e41db83ae06420e3c14f0a9211c411b41918016009c08b412b8856269c83a86750e86154c63585310a66118494c9006823f2cb474c4105965a34fa02ec16f00b903e673c8b2d1ccd03560a680d5020a3aa207bcd4b103a351206ac0ad027603e46f7404788be1174547944d06e100a618f8fd8804f035401480270a92032c13b4027808e009c75f402981aa011c01480271d7e15244a384710292002c23c8d4f1bf201048f291b907e61e543cc879b1e521ec481280ed27d2003493980f681ab06b4023c0470052009c23c80d50196043c08f854908e20aaa08fcccd007a047c7538d650f123ca48288e5a823f33341358539296e3af433a8c6b043229041ad8a09094a0c3c52b40d5815a035406640f7899610d42a98743155614cc5bb811f0cce2d7a06ac0270052011c06a847908e2152433a855316e903566a480d51d4e479c72d40d58aa601ee33a8aa2808f00a401380ad08f2065c2a4814908e2251c11b810b0382011c0ac80e313c609e49ce8a7f1efe4a5c8d94047832e02248f283f31e66038a014c02700523afc1608ec48053009c03d810f015a11e4023802901aa062c09d89f508e23aec07b8df281ab035475d8549029211c411b810193c6056474740d5807a0144160930521d61e940a38f751d1a01cc5fe82111c6101ee013807b014b032c05681890322065a03dc027008f011c75d8d4b0a9247941f981ec808f0b041518d48804f011c0e3807b03b602946698e6121da4bcc6fc80271c6d029666986131d8901ee0e38047021e076c03d854f01aa0294a5b8101015a02541bb81dd048609e40ec812a83bb153c25f842b0cae1fbc7e1412b979e339a052c047038e076c087807b01aa0294080cddb21da32ba052c42b097e153c7f2809506ee043c056824304f204ac5ed819303b2192c32b93ab1f8602941f68fa502020e841e881fe83b302a4506419399ce2a640f0412b897e14b41b583971441035605680d480f702b403d818b027602e44e98147026232546fa8de500a200f498292e10f4a375c7ba90588173057c05481f503b227b203dc095085602b40ad84c506d217cc03d812b0172397465790f51cad02e612182790326051c0ee80b91d523a3c94281ea817301440bc842121ea02e474481ab03d74b840f541dd999232f494292e11949064e0c9803d21d63aa40ee90508327333ca798cc880f7025421584c506d2056c03d8e5d0a8609aa03dc5f3048609e4123814700f633447618e9100a205e421092e1017206ac71a407b84860a040c9807a848f276432589e883b7011c16141c7a9a6011e0e380cb038e011c0ed854f0896353ca8f8e6115462d1475641db808e3b141518d4e838f011c0d641b1aa2a1582023c0470196011c05681db036249fc0e38e570bf635143d081450dea3f520d8c54f25160f840d88aa306ee0db432688d31f463f0a0edc047015a076c1238b2d1a96479c72e42479a8a0a8c75441db87c24c2494581db031604ec48189f315a621ac32384c107a5076e1f0928b08560264262806d1de20574323927f2809011e02391a903b6071c0d141dba352091a023d0ab012a011c1bb85f3030a038c12182790502034497081c1075e1f343f48f491e6e073c0a3815b03b6192c17d808713d10a061218364848f062459681a2808f011c0c481850a86091ca85810a848f10840bc92df0476038c13c8455227e0ebc10981c125c2034211bc3af1db907f62a780e483634a2c3238aa280db0f84984806d1e1244041ed40d583fa03542a781b083fb056c06a81fb8e5607820fac55503e3150c0bc89f6825710ac1ef8431204e01b4095944f07b5072e0a381c083372cb46ae419182f2155c2a4847908e228fc0c88ad4823342e489140d3848e06ac3f187b101a608dc8538a2682233ebc64e40f59c2a43b467740e587ca2b1a069cf6f014102f6a4e812c816b0514020854908e246e48f28b390f2a1e643cd83f31e521ec48128f53253a289c0cf81a709d2003405a80bc8127032c08740358a920aaa013c54f25c206c2005d2c5015a009c005809b012600d426980d32132) (ReplayFast.packedGroup 6 0x46fa032c2eb1d89018e5cf8ccc80b710c4345902c80af0f7c03785ad0ce617bc79c85ea80a3084c7db4027813213141b4400b8a4e06d2000c0510002019401380570016076c2908f9319dd015e0058dfa804f002c028800100b6019402b815f004e018c034810f00da490c2348f9280d3331c65d823f00d101b6056828f1bc637b413c823f03b1018e02b805b02be0144000806500c6002c08780ad031607d467a8e1911323a3a032c05b000202d202dc05b0585018e00580f121da044a02dc02700a20004052805b015e002c0ff80411bf642a4757405b8002009c0288057014a002c0f580ad031604bc036930925160a3c02d8aa913dd016e9ce886b01fa1a6478981090b720c3433c813880af0004028800b00b60294065810f00ae077409e40578002009c02b80a480b7009c0008051014a02c402bc67b0e4e155427d805b22dd0006013800100c601440568057000a08143028d41249a154c3a184030256175c3bc4057800a032c21582050c0a350492685530e8604ac1f6865f00ae1de42d987210dc60b4c0de4063804e0004028806500c601763028005085602541b4820500b9019601380010106350403280512a1d01960138001000a032c087808a80c735040b2405d89da02a48d14001815a009c02880010053001421585530052001492685530e86015c39487210c0a081406687430aa610ac55194f702561a643bc86e305b23e944314057800a10ac30282050cbe18b43bb87710b9e0c2c1a8402980ca0332000c0ad019a009c031871700ae00a40568051031601fc9508163000a081407283e523521d7c3b38751042e2044000805d0be2089429a808480bb161431590850691000603f8e8f000212bc08f400180a201fc95080271d1e01740008104811702b4028818b010b04ec4e94063804e1814102862d0052015c2c282692345015e0568051031601fc23c92a102c6009c002842b0c0a015c031808b0e2e001421582050c0a51042688461261253dc3a8874d0109018e056805103164a840b1810f13a605bc0bc81150222384a02bc0ad00a201fc0138005040a18148d1862d016e078c2c081d300c6015c066406380a24a840b188f880af10ac1b4805720a60f2c39f84d108ca00dc03182071249015e9848103251500a60568027040a181463687290476098c31680b7019a01fc8d4802901f2017402b827907e60fe43778e308053014407b802901a902de0568051031601fc9508163004e001421586050566022e1b4813b11d501fe1618027000a014403f81fd0116001410286050e5e369c86a862d04c60f1a03fc02700a201fc045c161010502161138214810700142bb87270aaa016a03fc027000a01fc215803280ff18141028da704c60014397862d08561554a14807f010e020c02d836f0116230c35986e306d2164416c81b080b713ec27f920108ba11ea028c085001602b405b810f00a211e41478aa903b6287a028c085004e016c04c80a500a209fc2a782b080a3021405b805b004e056c84c800b19aa00f4028800b216a01d4725909b1d0902de02d8085016b032c052405b810a002c02d80b51d8235447d78cd4816b002c042805b004e029404c80b504fe153ca3581ff19aa2f0474a8051049641a205ac00b03fe3b1c9758cd480b7009c042805b014a026400580b7099609fc2f98ec11aa23134a508bc10a9246e402080b50f3a034c3cc40b780163b041608ec680db002c0568ec7058e42f202dc06d004e0214052805b015e002c0a38d511cc62d14757405b80163b1c2108179015a162c3e18f2900b501b6042806d00160294213842903da066a036c085004e002c052806d0a9e51ac74a406d810a002c0f68085014a002c0568d430336057403640a58016045a042c0b9010a009c3028005013210ac1b484c5095a08148f783bf08f202dc0a780a5021e0b0461c847113c602a41418a1304a238ca05bc0271d76150c0bc80b70f86162a000c1790a9243c418f80b722f61f0c000941910a902de21082051e52209c05b851904e61cc410b40858172039c042810f004e1814002809908560da426283bf08f2052416084710201039e05c80270c0a001404c842b06d2131426d40b9858602160138605000a02642158369098a12b41df80cb00ba0b042a491e51a95017675d8479004e0814002805d028a518402b83e116d1017621081790a8653ac08c87c3104e145c0738ea6804f009c0058ecd010a009c02e800b038e3b02049c10f0329021602e8191010a009c0058ea302aa0a52034c0ad051e0ebc6508cbb04f201a202ec027010a055408d80b9075e002c09a814700ba226470e405d83220214049805d004e055408d80b9075e043c0b48259026a22640ea816d1f8602a4507875b142d0756005819d0f863ca437491fe82d312fc0f081f113bd04d60058cf9194205bc09a819d0f8a394c65d40b98016331c8768dec80bb05a401380850236017400581eb015a062c0aa80930322043c05c814713a5046e0aa81910126021401384c502b6046c0f0810f03aa0ebc10081f18a9e10a43a981930a5907560058e94823705540498085032202b40878169075e051c0ad89df134e1fc42aa83db0236279c4f28761094627aa0b4c00b02aa009c0428cc70c263a3a0aac169012501760058e931c3a017478240f58a923f647b693e88127)) (q (ReplayFast.packedGroup 6 0x1cc3d7947a81f71f4c3ea8f670f2251ec00681cc81ab047c04481c10012000c0df8189075e254c0858147007a012c07180fb0c2200141328061022e4b7c2ff81970a7e069c3e287c70f1a3d247ba8f59001e004c0d480d481f7000c08f8089037e06240e083af12a6042c0048147035a0a6c0cb918926ea14e438384eb034e03643e287cb11b61e347e4861b179a0a942b582b7030d037e015819d0aae06740cb81490056062429f811f011203ec08581590006037c0df8a7713ce098429a8a6901a10676015818901f6505c08540fb823e02248818171026203ec79381970f86057c39591cd033d037e0c480df00964b840cb80fb0216512c059c1d301c500ae0ea811f0112072401581cf0116047c04481d5039200ac059819d02be00b2015c1010306132c00481c102b200ac09341d3848606b20e4c1d90382051c0ea811f0112074c0ce89d702b607220ecc1db03b2022c0ea81ce83b7075408f80890202060c2658159024e007c0e992df13ae05240cb41d98006075408f8089021604c4016815f293d075608f808903aa02a405941d5800606fc01e823b020210dc08f8089012e060c26580a92366049c189802501b20da420285f304e641c4071823526ea1f842e3819683a7000c08741cf8442047c04480b3033a057c0e4c003032e043c392419d821604c4058c1c10216038c05893cd022d02c60e080e3075e042c045819d0162065a0cec08b0382038c08580b5a2d6394c7e740b3821604c405981c1033a022c12c80e3039e02d42fd8b83096a1f02042c085278d06760e08117279a038a05ad3d9032d02ce085813127b2047c04480b304c203dc0d6819701c6090c2388a748167065c07b81ad0216140400181bf036e06e408080d1007e084405a874301c60d043eb81850ae219c45358aad157e50ec0ef832b152e0c5c059838c816b000c0df80b5022d047e00192ba81430a7c030c08b022e09ec07140038222000c044811f00c2042c00281ad04b602843cd90250f321ec43ca8f270f3a19440db81b9008203748818a27031242c40cb847308da154440b874302da22740ce93af07f212f41d381c10e561ddc33888910c321cec0c24061822204040018005011206b412d811f01421e6c81287990f621e743f1805f00c2065c13881c904e644440714061822204040018005011206b412d811f01421e6c812805f039209cc0808005011201040d6825b01421e643d8879d0fc604945e180e30bf640bc7ac823501a2004c0d4831301d60adc024805f03de025c01b806121b61dfc183826f02ba1cac1d9837c83933bdc202816d1c7e0622000c001240d06f60008db2836b00045e441b1800235f20d1c0011afd066e0008d7a83230004640418d800235e20bdc0011b3105e60008d9e82eb0004646416f800236320b4c0011b11055e0008d8a82ab000467d40438002010a0a9c0011b4905460008db4829f0004643413d800236ba09cc0011b5104de0008c84826b00046d8412b8002364a091c0011789047e088811b828a022208cc25702ad033e06790488007000c0714113a0aa434c09140f3a83a03ca001c113048200b408c811b035a045c0bb827b02521f143f48879075e0ec41d5829f03824d8c2a88003031216fca6c81f7023e03441c39392823f06dc0dc80710376086c3ec81451c7e05d43fd411b805a046426281130e4e4c8c27b81c1039214e412082b48233044c01681192486044c120810b1f2e062208cc2410202017c04b81ad022e042c8e3827b02661e743cc9281022a19443f187b10416012487184df0ad6001c0d490dd006d04560688fdb022d044e0888088805b00040164111818a0402084c2ed05d20b9416c910904050416395931326ae0632081d50922050406000817a81fb20943ca88190f3a2204328804102a2097c04685f52932106c2cd93f321c6423c8458fd50c7a1bac22b856d0ae60e3c80640fb81ba403a07cc7bf0f7a1f8c3cd8ae5237d03de0008005005903c60df8189159a042a069c25b01a503a666680010c6e00b406480e7800236b2072c6990c1e2ed206fc0d1047a038a06ad0e91799034e0508f2123bd00469848427091a0044307868706f61122058c549026d00b6016817a815f0cb418a808513b900be23c94ee805b065c01780c5005a06b408b80890082096c7c6879d0f321f8c3d880e303d21b6a017c10f08f211c42a48a41147e00bc3b787630eb21da42ab85bf145a29145238a430a0222b2036c2a123963b92016c02d00da0276062808880db11c423c810f005e19dc520402f87de28ca016c1170a9231a425792bb031212cc25a805f0c2200b404e81bb0216101413980e308e209040bb8b3900da1fa401782a0813b31a425a814d008202bc04e84050f3a09cc3f180df1ec20342016c02d009e053405840af81f63f6c074402d815e03140e083af029e05ac238847913c600b454e40af8a9207041d7814f034e1f140df811701c6002401e8471015d02e68e493f8815f17fc13d80ae816f09ec3288fc90fc6438c14f86db0ad6339205ac0d10103020407140b181a23f6c07140af8f1a3d2488780ec815b04c40b889d2814b0964152408b800a06b202dd271297d015e339805707be4eac02d40858e020b341b44083830a15d4068407f8312121c0d1406f8482041a036c15308e23d547ec4069a2ea) (q (ReplayFast.packedGroup 6 0x8d40949281002e0e9c9a38ccf00862ad459b877706e61cc45ad807d0c7d017602d804b006203a40df814f018e31dc0a68cbd00ba3f643ce87950fc632bc7ed86db194a005c131884f04722cda02ec1bf029e031c0be8c7680b700c42a480e8809700c40748549009609ec657404b837e19ec669814f018e31dc01880e904b63f643ca808d0bea19f4668879d0fc6016c9a38ccf11020534a3292810b8618fc398804a80b7005c36d8cae809700c407481bf029e031c63b845110761a6c64a40438aa606fa018c1bf029e07cc0218cd30bea00c464a91c70f2a012c9a48cce8097010c6698031192a471c3cc87b10266034c38381bf02fe4352021ccaf02fa06fc0218cbd0e5e00c464a81330082037405187950f323c9c3d890cd199e4354022c4692161010e13d843f006305f465781450082028c3ce8fc9037e4f3c0eb8cbc805b051408c401f976a42b200dc42d0996060c2b24013800a004c00d801f018e070200fc005018e1c7c30482670c620814016401b80261a4c34386970d2a1a3c04a83a3000a10b40014013800a025402180130382099c81d92e102be1cbc00f801b07fe10049988031014d006e02180130382099c81d801b003e0014062872f02be4b84022802726ea51ac77c8607021e02fc86c804b0c3a1afc2c88a3727ea0fa2025c10f03821cbc31a876f0706070c62e81d107de2b845798297142101160e0872f008a187c025838106fe1b0ca70404ba1de0cac1ce80c2808b070439780a68087004c07b403186d203040934013818e0016034815300c206bc04a860506d200c426684cf008605bc00280450572053c10880fb002605ea018c06902a6001403081af00d200c404a860506ee059484c805b028e0ae40258191026e05d406e83af04a20c54067404b800a01840d7806900620254302837702ca426402d82b9008a01740cd8211009501760a3800500c206bc0348031012a18141bb816506d2426402d84ad164a1eb43d88f270f8e3efc18a92b302f1016e04a818d02ae05a409883af015e36e4042403180d20184102800500ba00c484c908500f2016c0a3810f13b5016e0c581b11d1e04c40b88a5e806301740c5806900c208143028005006252fc02d810f00f20a2c0d880ad1d1d0176034806100ba059203cc169031a04ac20c815680d33504030400580d2032c002405b840a18141338265291242143164043835e181410291ef0462016a002c005008501a631b80618202017e01b810f051e2aa40f2404b81f6004a023c0450422449c7034015802a00dc14a401581ce00540258047006e043c33e8a3680974b8401b815304b219f4024c10f142e051c0548194808f05bc02385bf0c22163c0658229089e0aa2023c047081605ba023c14f07ca04d201bc0cb020100ae23880e6802709147a34009812e18e2001c037005a00ac0688047011200dc08b800308d2040497081c10012012413281ad0102038c13d81c1075e4ee43f4878d1e92444400993f68093011c044802b01a24b84080804b000611a405592df018a04bc05880f0808f011c12080e2808f051402381bf007600dc08b800308d20404605879d0f321f8c3d88e0721620364009810b0092065c11181890996060c096831300c1012602381bf007605146058799000611a43d88e0701de42c4085801301b21e6c812879d0fc600dc08b84c50092070402f8061a65a038a02fc313017901260ae80e328be45ca023c02b01a200dc08b8003008e1844030804903820ebc19c40498c2211a413180e300c201040a28049048217fc051879d0f323f243f187b101423d641058013035203ca023c041028a00ac0688049006e045c0018469035a096c7c6879d0f321f8c3d880e3016e1b6c15b937e806f0404002804700be0444044927f028a01a401b81c1075e01e45948273067901e6080804700be0444044808b000a49fc034803703820ebc7c6879b204a05147504069820207bc74f8289021652040c44037800611a4015808b008e04440448145008200147c687990f62038c196927f006e03b40808047000a0444044808b1f1a1e743f1927f00260374888810b04e609f201bc5fb02023e343cc87b10f3a1f8c020814501a2012402f8097036e06e40928bc301da036400980dd01b600dc798911103660e2c17782f104ea201c7ee4047811600ac068800308d206fc071804700f24b84044824f0076027c3ce87990fc61ec403f80692162042a034c46902ba381c06c801300d101fe970811a80f311e40014047800611e407181c1075e000c23481cb008e042c04580b501e1011e080843901ae072c5e1812500064dec0ad84c5004e011c0f783710c16441c0708551021e413421e807f13c900ae0dd800308d2040407181ab047a01140158089028a0454051808b0f3a1e640f387e31eea1ec40c2911504e6491c0df805f020242c40858405027d00ae00184790056038c0228079022206fc108808b000a08f40dd800308d20274041858f0452043c503409d811617ec08085050f161e347a490b102164dec124813e80f3040403c8081818a06fa03cc081022d00ae0018469038200ac0df82b9028e01140778f670f36040412880a3013900ae15c8147008a094410880fb01de07147b3800f00f1000e00181bf005600f406f81c1001203540688211057203ec0e2800f0026) (ReplayFast.packedGroup 6 0x8a004c0290012004486a40298a9e010c393867b017200a203cd2d9002e017c96c80631e0e3f0a02fc003002e02dc96c854f016a017c9158161237a064c03c80a900da0c945118a28815312fc2a7874d0151008e4458022816f001c00140b59a7a343c18a8d2c8163018c8b4407184f6090c150404d80e20132057c071045502b602b83268157015c8d040a980be14b2033c0632365016e00a800280a3153c02880671dce0184036401180b645b423d40078022001a03ec3df00f9029e17093b2808715548ab872717f1000602180008013002400040a5880a0002050c41f00010276204800081330aec00040978bba000204ac3c10001024ea748000811b4534000408b97260002002c005076d02269558000810f48bc0004085a83e0002041c209000102069ae800080ff3e1c000407da4ee000203dc005071101e6002837a80db4634000406b83020002034c0c30001019e033800080c7060c00040618176000202fc4370001015e216800080a301ac000404b814608443ce912d0f3101265018a0b0946281201bc25b21c6034c13d91ab00c64f3c35488a0806b00143a586fb099100ce52b8a090b8a2952017c001099e012a014cf8f0ef5005e00b8015004d005e000802f0192043c015847904d600c451b924d0cfa00a400b40318002060c226844f107629044fc8199094a28c43ab8a56805f000406481450136058c049402b8002154c8a64029800201ac0188b92802f000400d85dd002e042480c40278002518423c80c9021e00d46a4401f93ea28fc0cc8a2c8037000400d800280331cbc33c834a802f001434a80e4802b031c000401181920002002c0970003001400080e6800b005c0038101000a11340438549002900160808011000a10a42a98452802f01c414a8100802b00040174011820219d40028553000211c423c8549147e09745548b48800b0004073813d000a000423c802b02020524811884110923c9c7209103034600440aa8015038e054a00ac0cb02b2043c4f14011808231040bd4005827a14ec2578001005606f400291d902a9002e098800a8003000400881bd000a05540a2813d0202005400b842b0c0a009c00581a2802f00140aa81450232002c0a981a302ba0a3c5548a80802b06f433d81008003004409e8101000200dc0aa8145002d0006008813d0a86000409a86110202001c087803d0032055400a81510ce6007c0a3815325c205bc02b91290271007e00f815b13d1006609e810129ea50fc09c4001803205542df8611002204f42a18037000e043c014814702a64b84000858f045252c45034029807a040400f815b04a9007e09e81a3031604ec06e910313a627dc3dd8f2702be13cc3d887c302a627ec075834703410066008813d028a040400bc00b034604640eb81528023006404d80110082007c0de80cd0202153c03d817b0bf61bd400b401f8022006404d83bf005100460308101085200cc09a801902a20184080801107c204e402081450202153c25f8429003e028c3ca87990f3620643d8902521163ef4240800d0a5e03b40b6941880230064008801f848205ea008c15100c204049d580190082051409181b50a9e12fc05187990f6219ec0de80d30e0e13dc234806902e6068c04c80510022007c0a940198202055402f81010cea055408080050196001c2a781bd02f6090c0878019027252dc09a8219009228240a992e10451006608080050196001c01e817b037a0ee402a8d650f1601b40a992e102be05bc00c822f01ba068a036c101000a032c0de817b04860122034c6990d1211ea031c85f115e17d403682a1053e106ca0d406180c2033202ec2190a16337c052405b8d0e518a028c54f2841012e3048043812e10b41b44031812e09fc32a8404803f03f409c401784b63f72005c1710205001e0038ccf003e0cb4021801318ee018c00f832d0086004c63b801719aa053c1e0860500162e2c5c384090e5e3344316801d006232ba021c1bf029e031c6698c77292e31dc0038ccf00863e5c64a4043837e053c0638caf19a631dc1278007199e010ca428ccc808731dc00f800b02ba05142bd401f800e333c0df814f197a031c0168c768017005c66a8675037d001e0df814f002e33540038cbd0016333433a81f90de650a439583cf1839002e0df814f003e334c0638c7704b6005c66a842d1fb21e743ca86750e86154c3f18819195e17ec021853316ae14c4203800b0902203c32f8cc904e6165c7ac800f0799010e0df814f002e335400f8cd3018e31dc00d8c9504b63f643ca88190aa61d0c33a816d017e3e2c1168661001a12042cb8c6b06b60f346644007837e005c66a8675065a007c669801719aa06fc0a7842d195e09340218c9502860c54063826f18ee1d0c0a591c701f23cc4537879d000e059c3f1811301763f0a021c01719aa06fc00d814e803f005c66a81bf029e0efc1e08c95095a031c00f8c77197a095c1078cae803f053c00b8cd5012e0edc6668caf0a92005c66a814f012e0edc66681bf018e31dc1df8c950c0a10b4247820517162e1c3f2879b1ea60504383801f234618b46688263006315ac0288ca4802f06fc0a781f3002e095c01880f501d1005e657803101d206fc0a780c718ee0174669825b1fb21e7432890e30fc622043ca814d01a61c1c2fa805b0096023465e827b0db6)))) (q (q (ReplayFast.packedGroup 5 0x400d8003002a09bc508844d09290016000801b0006005405b800504de48aca9c89d6800b000c00a80051a1e002c0fd8d4a800b000c00a8a25016e000400d8c0b0f323dd43d880050006005451280b72456004c00185430aaa279a009c0b70002006c60587991eea1e743f188811f92194401d800309a639747628d650a1600dc7548ec300fa3b1a007ca83016d00160018015144a02dc1d68ce68003000433d800280030014001801f00020cb40098555000e024c0078019013a0f7c6a28d2d1a42354402a803f07e24b3a007c003000e007401e800e803b0014000800303ae0cb40098d0f2486002c6a5400f800a000419680130006001c6a6850b0f161e340eb80451a1d0016002800300021cbc2aa81d7000e376c099800f0476094c9aa8e1f09ee006423480dd00ee397a007c0030002075c6ed8133000e003c70f8019020e397a007c003000e00ec00081d71bb604cc05187991eea491a002c0050482000c00f80010aaa075c003800f003a006404e8c651c7237ec757821102660a4200ec003000e00ec00081d7003e1cbc7658df704660264099856b009638d2007c0030002001c0eb8241065a004c5128106800b09040018041028a028c3ce87990fc63dd436d800f1c76001a000c0030e4e0054000800527560784012802102c2020401580290149000600a801f00ae1c9c2aa80010ee20cc401a920d013209a2000c72700660054021855516fa007c04c801d000200e4304802280870ca413486b318e900e65be801d202a13da019c015003e015c39380210d9a155405686e10dba177c2eb85e90c5a0ca479d934d011e101c844845f09f61adc0b090c3010650b48708068804b153c86a81e11f1e02340b0402385aa0c2c82b40218006015c00f809d0aaa1c9c00a8331230e1dc41da80351246490c0f08051014a058200fc01f012e008c169828d05c20094003810d0126005401083df014e01b4030807b00722e946108bdf1aca04cc3c587970efa302a010c28d0d1a0b7c169869d05c202bc3718c3d043200cc94c8048803f008c1468025000e4db416982e1021a024c346804314921a7400a86e30bbe11eca4882af00be0084137872b09fe0dbc16e8105003e09ac24f8a4a80bf006c16982e1021a0a341368a168087009400382d305c2043434e8b190d1a1a7423d40258aaa008e53880070046009416982e1021a28ca012c02305a6001c170810d14e2113451f85491861008e2388c30803749fc00a80b280230044001800708f2518491582aa802315242a18d68801302dc02f84cb00c6006c96c80790162019c0968fc30a9e48ac012802b014a00a400484f50e9a) (ReplayFast.packedGroup 4 0x83410882ad001a01540298ea718461fec8bf8bcd0fe611d415e402380e600040068055144e3a9a010c0150039005e00a8017003b000401340178002001c00b801529420074000806f1cb50076003803b002e4b548bd4017802a35340008ebd002e024200dc0011d8a14ec75f400f80023b02005c0030013000400b40059cb6000600780b7000a000c000815f02ba343c01e800b1a961cac86a846921623d9c3c78d650a163514a1f8d4c800302dc0078005025e000c000801900b6002469e8d4b075e109402e87c31a9a2064a1f92f51a89006600a8d4e801f02dc002812f0006000404d803b001e00644458c0b0f323dd46b2850b1d5a50fc7644019816e000c000800f00760014097815d1bf2002c06e8ec50e56435423490b101fe3d9c10c878f1d923594a1f8eac801f02dc00c8f910f323dd43ca8f27007635942858003000a0574097872b001e11a486a801b287e047200dcdf722063b0a00cc0050136058405b8f910f323dd401d80190036000c05b8f910f3640949f4922b0f321ec47ba803b000a04bc6b2802d0a163aa475580ad22fe11a4018401b9aca3a2200cc0b700063e443cc8f750032142ca1f8e90803302dc7c8879b204a1e747e4825b000a04bc1d780a0802716ac0454005802600140eb8002802702dc9158005098a)) (q (ReplayFast.packedGroup 3 0x1c000816d034a1f140bb8e5a802b00040038015050e3afa00ac0190005004600f8002800f001c001400d80023522004c0010021001e0008017002a001c1d78021001a002400d8023004a3a3475d804f29ea01347538013011100960008021000e00ec8bd879b1ea61e643d88f75002e006c00680150012008c0558539294211c48f28b39008e087427440238002019200dc001000e005400b800d001248aca50867d074e09ac4f4844d0332006c0b5816313f21ca4017812100d61ddc04a874a801b003400b83df000e19f4929400d8002008412d80070076027c3cc8f75002a52841d883af07561ec401180750002) (q (ReplayFast.packedGroup 2 0x16c62a800c8007004402d801d0005001e0038070802b01f4001400180023af2009c0011d4d004600080150076427ca7880851d4e004475e80590a150046001800107be01f40098c65249a022c0438ec10a7216c400b807f000e00440008f091d76442449193f90736125c086868b13e250b40b88df2802f) (ReplayFast.packedGroup 1 0x16e002c02d800929e2016c0088013000600340c78f9100021e7400a8fc9001e001c00240118006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34100 : (runProg 6 (evenMask 217) (s34100,get4 s34100 0) p34100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s34100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R (R Z4942 u12 12) u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z6394,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2719 37),Z7365,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u72 Z178 72),Z3824,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 Z1158 24),(R Z5111 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2170,Z6732,Z2170,Z2170⟩,⟨(R u57 Z2916 57),(R Z7623 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4198,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z5397,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z6895,Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z7837,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z764,(R Z4564 u36 36),Z764,Z764⟩,⟨Z1551,Z5954,Z1551,Z1551⟩,⟨Z2574,Z7060,Z2574,Z2574⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,(R (R Z4975 u12 12) u56 56),Z1029,Z1029⟩,⟨(R u37 Z1973 37),(R (R Z6534 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2783,(R Z7492 u85 85),Z2783,Z2783⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3873,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5144 u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u44 Z2226 44),Z6777,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2946,Z7703,Z2946,Z2946⟩⟩,⟨⟨Z648,Z4312,Z648,Z648⟩,⟨(R Z1494 u85 85),Z5443,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2414,(R (R Z6949 u34 34) u98 98),Z2414,Z2414⟩,(R u128 Z3195 128)⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z4628,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R u91 Z1596 91),Z6060,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2613,(R Z7103 u85 85),Z2613,Z2613⟩,Z3382⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3742,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u24 Z1098 24),(R (R Z5025 u12 12) u56 56),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6557 u34 34) u98 98),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2829 u56 56),Z7537,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4052 u12 12),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1348,Z5193,Z1348,Z1348⟩,⟨(R u101 Z2307 101),Z6833,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),(R (R Z7757 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z680,(R Z4384 u36 36),Z680,Z680⟩,⟨Z1510,(R Z5532 u36 36),Z1510,Z1510⟩,⟨(R u44 Z2440 44),Z6986,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u128 Z3240 128)⟩,⟨⟨Z898,Z4692,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6118 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2649,Z7146,Z2649,Z2649⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3786,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,Z5072,Z1138,Z1138⟩,⟨(R u121 Z2102 121),Z6606,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2854,(R (R (R Z7594 u34 34) u85 85) u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4107 u12 12) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),(R Z5330 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),Z6854,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u128 Z3096 128),Z7787,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4480,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1529,(R (R Z5713 u36 36) u56 56),Z1529,Z1529⟩,⟨(R u121 Z2523 121),Z7011,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u128 Z3303 128)⟩,⟨⟨Z927,(R (R Z4911 u12 12) u36 36),Z927,Z927⟩,⟨Z1851,Z6258,Z1851,Z1851⟩,⟨Z2688,(R Z7328 u85 85),Z2688,Z2688⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,(R (R Z4948 u12 12) u56 56),Z985,Z985⟩,⟨(R u101 Z1902 101),(R Z6418 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2734 101),Z7371,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z186 72),Z3835,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1194,Z5119,Z1194,Z1194⟩,⟨Z2188,Z6739,Z2188,Z2188⟩,⟨(R u121 Z2932 121),(R (R Z7688 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4255,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1426 91),(R Z5404 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z6899,Z2389,Z2389⟩,Z3166⟩,⟨⟨(R Z771 u80 80),(R Z4580 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1560 27),(R (R Z5991 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R Z7082 u85 85),Z2585,Z2585⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),(R Z4999 u12 12),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1986 101),(R (R Z6538 u34 34) u98 98),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2792,(R (R Z7512 u34 34) u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z287 72),Z3877,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),Z6800,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,⟨(R u57 Z2951 57),(R (R Z7736 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z668,Z4328,Z668,Z668⟩,⟨(R Z1498 u85 85),(R Z5454 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2421,Z6956,Z2421,Z2421⟩,(R u128 Z3199 128)⟩,⟨⟨Z830,Z4652,Z830,Z830⟩,⟨(R u24 Z1608 24),(R (R Z6064 u34 34) u98 98),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2621,(R (R Z7128 u34 34) u98 98),Z2621,Z2621⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R Z5029 u12 12),Z1102,Z1102⟩,⟨(R u72 Z2044 72),(R (R Z6561 u34 34) u98 98),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2834,Z7558,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z386 72),(R Z4072 u12 12),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1357 u74 74),Z5215,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2316 101),(R (R Z6839 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7763 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4407 u56 56),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1514,Z5552,Z1514,Z1514⟩,⟨(R u44 (R u16 Z2448 16) 44),(R (R Z6995 u34 34) u98 98),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3251⟩,⟨⟨Z906,Z4708,Z906,Z906⟩,⟨(R Z1787 u36 36),(R (R Z6131 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7160,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5081,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2117,Z6654,Z2117,Z2117⟩,⟨Z2858,(R Z7600 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u10 Z478 10),(R Z4120 u12 12),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1390 91),(R Z5342 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),Z6861,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3110 57),Z7792,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4504,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1537,(R (R Z5757 u36 36) u56 56),Z1537,Z1537⟩,⟨Z2537,Z7022,Z2537,Z2537⟩,(R u128 Z3307 128)⟩,⟨⟨Z931,(R (R Z4917 u12 12) u56 56),Z931,Z931⟩,⟨(R (R Z1866 u98 98) u108 108),Z6288,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2693,Z7347,Z2693,Z2693⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3602,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1001 24),(R (R Z4956 u12 12) u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1959 37),(R Z6438 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2753,Z7375,Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3854,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5127,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2211,Z6745,Z2211,Z2211⟩,⟨(R u121 Z2938 121),(R (R Z7693 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z618,Z4272,Z618,Z618⟩,⟨(R u91 Z1430 91),Z5420,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,Z6923,Z2398,Z2398⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z775 u80 80),Z4596,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1572 27),Z6000,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u98 98),Z7089,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R (R Z5008 u12 12) u56 56),Z1063,Z1063⟩,⟨(R u101 Z1996 101),(R (R Z6546 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2803 u102 102),(R (R Z7525 u34 34) u98 98),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z321 u8 8),Z3882,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5165,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2281 37),(R Z6809 u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2956 57),(R (R Z7742 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4353 u56 56),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1502,(R (R Z5469 u36 36) u56 56),Z1502,Z1502⟩,⟨Z2431,(R Z6963 u85 85),Z2431,Z2431⟩,Z3211⟩,⟨⟨(R u1 Z849 1),(R Z4660 u56 56),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z6086,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2630,(R (R Z7133 u34 34) u98 98),Z2630,Z2630⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3754,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1106 24),(R Z5039 u12 12),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u72 Z2057 72),Z6570,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2840,(R Z7584 u85 85),Z2840,Z2840⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4081 u12 12) u36 36),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1377 27),(R Z5264 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,(R (R Z6844 u34 34) u98 98),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7771,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4440,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1518,(R Z5568 u56 56),Z1518,Z1518⟩,⟨(R u128 Z2464 128),(R (R Z6999 u34 34) u98 98),(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3293 128)⟩,⟨⟨Z914,Z4728,Z914,Z914⟩,⟨Z1800,Z6138,Z1800,Z1800⟩,⟨Z2677,Z7167,Z2677,Z2677⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3814,Z141,Z141⟩,⟨(R Z1147 u88 88),Z5091,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6694,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u128 Z2890 128),(R Z7607 u85 85),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R u10 Z483 10) u12 12),(R Z4152 u36 36),(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨Z1394,(R Z5359 u56 56),Z1394,Z1394⟩,⟨Z2368,Z6874,Z2368,Z2368⟩,⟨(R u57 Z3118 57),Z7805,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4532,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1541,(R (R Z5779 u36 36) u56 56),Z1541,Z1541⟩,⟨Z2548,Z7028,Z2548,Z2548⟩,(R u128 Z3311 128)⟩,⟨⟨Z935,(R Z4926 u12 12),Z935,Z935⟩,⟨(R u37 Z1878 37),(R (R Z6362 u34 34) u98 98),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2699,(R (R Z7354 u34 34) u98 98),Z2699,Z2699⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1008 24),(R Z4963 u12 12),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1969 37),(R (R Z6496 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7390,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3861,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1206 24),Z5136,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2220 u108 108),Z6771,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z7699,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z642,Z4296,Z642,Z642⟩,⟨Z1469,Z5431,Z1469,Z1469⟩,⟨Z2406,Z6928,Z2406,Z2406⟩,(R u128 Z3187 128)⟩,⟨⟨(R u16 Z787 16),Z4612,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1586 91),Z6018,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2597,(R (R (R Z7097 u34 34) u85 85) u98 98),Z2597,Z2597⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3699,Z35,Z35⟩,⟨Z1068,(R (R Z5018 u12 12) u36 36),Z1068,Z1068⟩,⟨(R u101 Z2000 101),(R (R Z6550 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2823,(R (R Z7529 u34 34) u98 98),Z2823,Z2823⟩⟩,⟨⟨Z326,Z3914,Z326,Z326⟩,⟨(R u10 Z1324 10),(R Z5179 u56 56),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2290 37),(R Z6815 u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2977 121),(R (R Z7746 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4364,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1506,Z5492,Z1506,Z1506⟩,⟨Z2435,(R Z6968 u85 85),Z2435,Z2435⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z878 u85 85),(R Z4679 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6093,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2642,Z7139,Z2642,Z2642⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3775,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1110 24),Z5059,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2086,Z6584,Z2086,Z2086⟩,⟨Z2849,(R (R (R Z7589 u34 34) u85 85) u98 98),Z2849,Z2849⟩⟩,⟨⟨Z406,(R Z4092 u12 12),Z406,Z406⟩,⟨(R u91 Z1381 91),Z5313,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z6850,Z2341,Z2341⟩,⟨(R u44 Z3072 44),Z7782,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z705,Z4460,Z705,Z705⟩,⟨Z1524,Z5606,Z1524,Z1524⟩,⟨(R u57 Z2490 57),Z7005,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u128 Z3298 128)⟩,⟨⟨Z922,(R Z4907 u12 12),Z922,Z922⟩,⟨Z1814,Z6162,Z1814,Z1814⟩,⟨Z2683,Z7312,Z2683,Z2683⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3820,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1151 24),(R Z5098 u56 56),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6722,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2897,(R Z7618 u85 85),Z2897,Z2897⟩⟩,⟨⟨(R u91 Z541 91),(R Z4174 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),(R Z5376 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2377 u102 102),Z6881,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3138 121),Z7812,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4548,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1546,(R Z5843 u56 56),Z1546,Z1546⟩,⟨Z2559,Z7054,Z2559,Z2559⟩,(R u128 Z3315 128)⟩,⟨⟨(R u27 Z954 27),(R (R Z4933 u12 12) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z6378,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2708 37),(R (R Z7359 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z979 91),(R Z4944 u12 12),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2720 37),Z7366,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u72 Z180 72),Z3825,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1160,Z5115,Z1160,Z1160⟩,⟨(R u44 Z2171 44),Z6734,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2923 57),(R Z7624 u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4214 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),Z5398,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2385,Z6896,Z2385,Z2385⟩,⟨(R u121 Z3150 121),Z7838,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z765,(R Z4568 u36 36),Z765,Z765⟩,⟨Z1552,Z5974,Z1552,Z1552⟩,⟨Z2578,Z7064,Z2578,Z2578⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,(R Z4994 u12 12),Z1030,Z1030⟩,⟨(R u37 Z1974 37),(R (R Z6535 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2784,(R Z7493 u85 85),Z2784,Z2784⟩⟩,⟨⟨(R Z272 u38 38),Z3874,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5146,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u44 Z2229 44),Z6795,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2947 57),Z7721,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,Z4316,Z660,Z660⟩,⟨(R Z1495 u85 85),(R Z5444 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2415,Z6950,Z2415,Z2415⟩,(R u128 Z3196 128)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4632,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1597 91),(R (R Z6061 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2616,(R Z7104 u85 85),Z2616,Z2616⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3743,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1099 24),(R Z5026 u12 12),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6558 u34 34) u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),Z7540,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z352,(R Z4054 u12 12),Z352,Z352⟩,⟨Z1351,(R Z5204 u56 56),Z1351,Z1351⟩,⟨(R u101 Z2310 101),Z6834,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),(R (R Z7759 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z681,Z4400,Z681,Z681⟩,⟨Z1511,Z5536,Z1511,Z1511⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6990,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,(R u128 Z3245 128)⟩,⟨⟨Z901,(R Z4696 u56 56),Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6126,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2651,Z7147,Z2651,Z2651⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,Z5073,Z1139,Z1139⟩,⟨(R u121 Z2106 121),Z6610,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2855,(R (R (R Z7595 u34 34) u85 85) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4108 u12 12) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z5333,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2352,Z6857,Z2352,Z2352⟩,⟨(R Z3102 u108 108),Z7788,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4492,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1531,Z5718,Z1531,Z1531⟩,⟨(R u121 Z2525 121),Z7012,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u128 Z3304 128)⟩,⟨⟨Z928,(R Z4912 u12 12),Z928,Z928⟩,⟨Z1854,Z6262,Z1854,Z1854⟩,⟨Z2689,(R Z7330 u85 85),Z2689,Z2689⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,(R Z4949 u12 12),Z989,Z989⟩,⟨(R u101 Z1903 101),(R Z6426 u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2738 101),Z7372,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z191,Z3837,Z191,Z191⟩,⟨(R (R Z1195 u85 85) u88 88),Z5120,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2196,Z6740,Z2196,Z2196⟩,⟨(R u121 Z2933 121),(R (R Z7689 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4256,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),(R Z5408 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2390,(R Z6919 u85 85),Z2390,Z2390⟩,Z3175⟩,⟨⟨(R Z772 u80 80),(R Z4584 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1564 27),(R (R Z5992 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2588 u98 98),Z7084,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u88 88),(R (R Z5002 u12 12) u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1987 101),(R (R Z6539 u34 34) u98 98),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2797,Z7513,Z2797,Z2797⟩⟩,⟨⟨(R Z298 u102 102),Z3879,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5158,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),Z6803,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u57 Z2952 57),(R (R Z7737 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z669,(R Z4332 u36 36),Z669,Z669⟩,⟨(R Z1499 u85 85),(R Z5460 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,(R Z6960 u85 85),Z2427,Z2427⟩,(R u128 Z3200 128)⟩,⟨⟨(R u1 Z836 1),Z4656,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z6070,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2623,(R (R Z7129 u34 34) u98 98),Z2623,Z2623⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5032 u12 12) u56 56),Z1103,Z1103⟩,⟨(R u72 Z2047 72),(R (R Z6562 u34 34) u98 98),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2836,Z7559,Z2836,Z2836⟩⟩,⟨⟨(R u72 Z392 72),(R Z4076 u12 12),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1358 u74 74),(R Z5218 u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2317 101),(R (R Z6840 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7764 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4408 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1515,(R Z5555 u56 56),Z1515,Z1515⟩,⟨(R u16 Z2450 16),(R (R Z6996 u34 34) u98 98),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3263⟩,⟨⟨Z908,(R Z4712 u56 56),Z908,Z908⟩,⟨(R Z1788 u36 36),Z6134,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7161,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5084 u56 56),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 Z2118 44),Z6666,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2886,(R Z7601 u85 85),Z2886,Z2886⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),Z4122,(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨(R u91 Z1391 91),(R Z5348 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2358,Z6869,Z2358,Z2358⟩,⟨(R u57 Z3111 57),Z7794,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4508,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1538,(R Z5768 u36 36),Z1538,Z1538⟩,⟨Z2541,Z7024,Z2541,Z2541⟩,(R u128 Z3308 128)⟩,⟨⟨Z932,(R Z4918 u12 12),Z932,Z932⟩,⟨(R Z1867 u98 98),(R Z6350 u85 85),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2694,Z7349,Z2694,Z2694⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1002 24),(R Z4957 u12 12),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1960 37),(R Z6442 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2771,Z7383,Z2771,Z2771⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3858,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1199 u88 88),(R Z5128 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2214,Z6768,Z2214,Z2214⟩,⟨(R u121 Z2939 121),(R (R Z7694 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z630,(R Z4276 u36 36),Z630,Z630⟩,⟨Z1447,Z5424,Z1447,Z1447⟩,⟨Z2401,Z6924,Z2401,Z2401⟩,(R Z3181 u64 64)⟩,⟨⟨Z776,Z4600,Z776,Z776⟩,⟨(R u91 Z1580 91),Z6006,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2592 u98 98),Z7090,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,(R (R Z5012 u12 12) u36 36),Z1065,Z1065⟩,⟨(R u101 Z1997 101),(R (R Z6547 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2804 u102 102),(R (R Z7526 u34 34) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z322 u8 8),Z3883,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5171,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),(R Z6810 u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2974 121),(R (R Z7743 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4355 u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1503,Z5474,Z1503,Z1503⟩,⟨Z2432,(R Z6965 u85 85),Z2432,Z2432⟩,Z3225⟩,⟨⟨(R u65 Z859 65),Z4664,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u128 Z1645 128),Z6089,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2632,(R (R Z7134 u34 34) u98 98),Z2632,Z2632⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1107 24),(R (R Z5043 u12 12) u56 56),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2058 u102 102),Z6572,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2841,(R Z7585 u85 85),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z4082 u12 12) u36 36),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u91 Z1378 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,(R (R Z6845 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7772,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4448,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1519,(R Z5582 u56 56),Z1519,Z1519⟩,⟨(R u128 Z2469 128),Z7001,(R u128 Z2469 128),(R u128 Z2469 128)⟩,(R u128 Z3294 128)⟩,⟨⟨Z916,(R Z4904 u12 12),Z916,Z916⟩,⟨Z1811,Z6140,Z1811,Z1811⟩,⟨Z2679,Z7168,Z2679,Z2679⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3816,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1148,(R Z5092 u36 36),Z1148,Z1148⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6702,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨Z2891,(R Z7608 u85 85),Z2891,Z2891⟩⟩,⟨⟨(R u10 Z484 10),Z4156,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1395 27),(R Z5363 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,Z6875,Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z7806,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4536,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1543,(R (R Z5783 u36 36) u56 56),Z1543,Z1543⟩,⟨Z2552,Z7029,Z2552,Z2552⟩,(R u128 Z3312 128)⟩,⟨⟨Z936,(R (R Z4927 u12 12) u36 36),Z936,Z936⟩,⟨(R u37 Z1879 37),(R (R Z6364 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,(R (R Z7356 u34 34) u98 98),Z2700,Z2700⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1013,(R Z4968 u12 12),Z1013,Z1013⟩,⟨(R u37 Z1970 37),Z6498,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7393,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨(R u24 Z1212 24),(R Z5138 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2221 u108 108),Z6773,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),Z7700,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z643,(R Z4300 u56 56),Z643,Z643⟩,⟨Z1470,Z5432,Z1470,Z1470⟩,⟨Z2407,Z6929,Z2407,Z2407⟩,(R u128 Z3188 128)⟩,⟨⟨(R u16 Z793 16),Z4616,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1590 91),Z6040,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2600,(R Z7098 u85 85),Z2600,Z2600⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z5019 u12 12) u36 36),Z1095,Z1095⟩,⟨Z2011,(R (R Z6552 u34 34) u98 98),Z2011,Z2011⟩,⟨Z2824,Z7531,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z331 72),(R Z3934 u36 36),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u10 Z1327 10),(R Z5183 u56 56),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u37 Z2291 37),(R Z6816 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2978 121),(R (R Z7754 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4368,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1507,Z5510,Z1507,Z1507⟩,⟨(R u44 Z2436 44),(R Z6969 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3234 u64 64)⟩,⟨⟨Z883,(R Z4680 u56 56),Z883,Z883⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6094,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2644,Z7140,Z2644,Z2644⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3776,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),Z5065,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2093 121),Z6586,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,(R (R (R Z7591 u34 34) u85 85) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4094 u12 12),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1382 91),Z5315,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,Z6851,Z2342,Z2342⟩,⟨(R Z3074 u64 64),Z7783,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z706,Z4464,Z706,Z706⟩,⟨Z1526,(R Z5634 u56 56),Z1526,Z1526⟩,⟨(R u57 Z2493 57),Z7006,(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u128 Z3299 128)⟩,⟨⟨Z924,(R Z4908 u12 12),Z924,Z924⟩,⟨Z1815,Z6238,Z1815,Z1815⟩,⟨Z2685,(R (R (R Z7322 u34 34) u85 85) u98 98),Z2685,Z2685⟩,Z3512⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3821,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1152 24),Z5100,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6723,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u128 Z2899 128),(R Z7619 u85 85),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4176 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2379 u102 102),(R (R Z6891 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3142 121),Z7815,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4552,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1548,(R Z5853 u56 56),Z1548,Z1548⟩,⟨(R Z2565 u34 34),(R Z7055 u85 85),(R Z2565 u34 34),(R Z2565 u34 34)⟩,(R u128 Z3316 128)⟩,⟨⟨(R u91 Z967 91),(R Z4935 u12 12),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6381,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2710 37),(R (R Z7360 u34 34) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R Z4945 u12 12),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),(R (R (R Z6412 u34 34) u85 85) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2729 101),Z7367,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z184 72),Z3830,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1164,Z5116,Z1164,Z1164⟩,⟨(R u44 Z2172 44),(R Z6735 u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2929 57),(R Z7625 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4216 u36 36),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1424 91),Z5400,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2387,Z6897,Z2387,Z2387⟩,⟨Z3155,Z7846,Z3155,Z3155⟩⟩,⟨⟨Z768,(R Z4572 u36 36),Z768,Z768⟩,⟨(R u27 Z1554 27),(R (R Z5989 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2580,Z7065,Z2580,Z2580⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R Z4995 u12 12),Z1031,Z1031⟩,⟨Z1983,(R (R Z6536 u34 34) u98 98),Z1983,Z1983⟩,⟨Z2788,(R Z7495 u85 85),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z284 72),Z3875,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z5148 u36 36),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u44 Z2235 44),(R (R Z6796 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2948 57),(R (R Z7733 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z665,Z4320,Z665,Z665⟩,⟨Z1496,(R Z5450 u56 56),Z1496,Z1496⟩,⟨Z2416,Z6951,Z2416,Z2416⟩,(R u128 Z3197 128)⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z4636 u56 56),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u91 Z1598 91),(R (R Z6062 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2618,(R (R Z7118 u34 34) u98 98),Z2618,Z2618⟩,Z3385⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3746,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1100,(R Z5027 u12 12),Z1100,Z1100⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6559 u34 34) u98 98),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2831 u56 56),Z7541,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4056 u12 12),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1355,Z5208,Z1355,Z1355⟩,⟨(R u101 Z2311 101),Z6835,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7760 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4404,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1512,(R Z5544 u36 36),Z1512,Z1512⟩,⟨(R u16 Z2444 16),(R (R Z6992 u34 34) u98 98),(R u16 Z2444 16),(R u16 Z2444 16)⟩,(R u128 Z3246 128)⟩,⟨⟨Z904,Z4700,Z904,Z904⟩,⟨Z1765,(R (R Z6129 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2656,Z7149,Z2656,Z2656⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5076,Z1140,Z1140⟩,⟨(R u121 Z2109 121),Z6614,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2856,(R Z7597 u85 85),Z2856,Z2856⟩⟩,⟨⟨(R Z455 u74 74),(R Z4112 u12 12),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1388 91),Z5334,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),Z6858,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3105,Z7789,Z3105,Z3105⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4496,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1534,(R Z5721 u56 56),Z1534,Z1534⟩,⟨(R u121 Z2529 121),Z7013,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u128 Z3305 128)⟩,⟨⟨Z929,(R Z4913 u12 12),Z929,Z929⟩,⟨Z1863,Z6264,Z1863,Z1863⟩,⟨Z2690,(R (R Z7343 u34 34) u98 98),Z2690,Z2690⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z995 24),(R Z4952 u12 12),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z6430 u85 85),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u101 Z2740 101),Z7373,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3839,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5123 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2207,Z6742,Z2207,Z2207⟩,⟨(R u121 Z2934 121),(R (R Z7691 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4260,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1428 91),(R Z5412 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z6921,Z2392,Z2392⟩,Z3178⟩,⟨⟨(R Z773 u80 80),(R Z4588 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),Z5996,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2589,(R (R Z7085 u34 34) u98 98),Z2589,Z2589⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u88 88),(R Z5003 u12 12),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1988 101),(R (R Z6540 u34 34) u98 98),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2800 u102 102),(R (R Z7522 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5161 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,Z6804,Z2276,Z2276⟩,⟨(R u57 Z2953 57),(R (R Z7738 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,Z4348,Z670,Z670⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨Z2429,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2429,Z2429⟩,Z3201⟩,⟨⟨(R u1 Z840 1),(R Z4657 u56 56),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u24 Z1617 24),Z6080,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2626,(R (R Z7131 u34 34) u98 98),Z2626,Z2626⟩,Z3412⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3752,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1104,(R Z5033 u12 12),Z1104,Z1104⟩,⟨(R u72 Z2055 72),(R (R Z6563 u34 34) u98 98),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2837,(R (R (R Z7578 u34 34) u85 85) u98 98),Z2837,Z2837⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4078 u12 12),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1364 27),Z5221,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2320 101),(R (R Z6842 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7766 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4424,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1516,(R Z5562 u56 56),Z1516,Z1516⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z6997 u34 34) u98 98),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,(R u128 Z3291 128)⟩,⟨⟨Z909,(R Z4716 u56 56),Z909,Z909⟩,⟨(R Z1789 u36 36),Z6135,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7164,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5089,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6682,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u128 Z2887 128),(R Z7602 u85 85),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),Z4140,(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨(R u91 Z1392 91),(R Z5353 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2365,Z6870,Z2365,Z2365⟩,⟨(R u57 Z3112 57),Z7803,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,(R Z4516 u36 36),Z724,Z724⟩,⟨Z1539,(R (R Z5770 u36 36) u56 56),Z1539,Z1539⟩,⟨Z2542,Z7025,Z2542,Z2542⟩,(R u128 Z3309 128)⟩,⟨⟨Z933,(R Z4922 u12 12),Z933,Z933⟩,⟨(R (R Z1868 u98 98) u108 108),Z6358,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2695,Z7351,Z2695,Z2695⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1005,(R Z4959 u12 12),Z1005,Z1005⟩,⟨(R u37 Z1961 37),(R (R Z6493 u34 34) u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7386,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3859,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1202 24),Z5131,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2217 u108 108),(R (R Z6769 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7695 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z639,Z4284,Z639,Z639⟩,⟨Z1455,Z5426,Z1455,Z1455⟩,⟨Z2403,Z6926,Z2403,Z2403⟩,(R Z3184 u64 64)⟩,⟨⟨(R u16 Z780 16),Z4604,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1584 91),Z6014,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2593 u98 98),Z7092,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1066,(R (R Z5014 u12 12) u36 36),Z1066,Z1066⟩,⟨(R u101 Z1998 101),(R (R Z6548 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2805 u102 102),(R (R Z7527 u34 34) u98 98),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z323 u8 8),Z3884,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5174 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6812 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),(R (R Z7744 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z674 16),(R Z4356 u56 56),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1504,Z5479,Z1504,Z1504⟩,⟨Z2433,(R Z6966 u85 85),Z2433,Z2433⟩,Z3231⟩,⟨⟨(R u65 Z866 65),Z4668,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6090,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2639,(R (R Z7135 u34 34) u98 98),Z2639,Z2639⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1108 24),(R (R Z5047 u12 12) u56 56),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2064,Z6578,Z2064,Z2064⟩,⟨Z2845,(R Z7586 u85 85),Z2845,Z2845⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4084 u12 12) u36 36),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u91 Z1379 91),Z5278,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2335,(R (R Z6846 u34 34) u98 98),Z2335,Z2335⟩,⟨Z3052,Z7773,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z690 10),Z4452,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1520,Z5587,Z1520,Z1520⟩,⟨(R u128 Z2475 128),Z7003,(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R u128 Z3295 128)⟩,⟨⟨Z918,(R Z4905 u12 12),Z918,Z918⟩,⟨Z1812,Z6154,Z1812,Z1812⟩,⟨Z2680,Z7170,Z2680,Z2680⟩,Z3495⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3817,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1149 24),Z5093,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u10 Z2136 10),Z6704,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u128 Z2893 128),(R Z7609 u85 85),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R u10 Z485 10) u12 12),Z4164,(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨(R u27 Z1396 27),(R Z5369 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2374,Z6876,Z2374,Z2374⟩,⟨(R u121 Z3136 121),Z7809,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4540 u56 56),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1544,(R Z5798 u56 56),Z1544,Z1544⟩,⟨Z2554,Z7031,Z2554,Z2554⟩,(R u128 Z3313 128)⟩,⟨⟨(R u27 Z941 27),(R Z4928 u12 12),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z6366,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),(R (R Z7357 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z4969 u12 12) u36 36),Z1018,Z1018⟩,⟨(R u37 Z1971 37),Z6518,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2780,Z7395,Z2780,Z2780⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3866,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5139,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2222,Z6774,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z7701,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z644,Z4304,Z644,Z644⟩,⟨Z1473,(R Z5439 u56 56),Z1473,Z1473⟩,⟨Z2409,Z6930,Z2409,Z2409⟩,Z3192⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4620,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u91 Z1591 91),(R Z6050 u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2604,(R Z7099 u85 85),Z2604,Z2604⟩,Z3378⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3727,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u24 Z1096 24),(R Z5021 u12 12),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6554 u34 34) u98 98),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),Z7534,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u72 Z332 72),Z3946,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1329,(R Z5187 u56 56),Z1329,Z1329⟩,⟨(R u37 Z2296 37),(R (R Z6829 u34 34) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2979 121),(R (R Z7755 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4380,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1508,(R Z5517 u56 56),Z1508,Z1508⟩,⟨Z2437,(R (R Z6982 u34 34) u98 98),Z2437,Z2437⟩,(R Z3236 u64 64)⟩,⟨⟨Z894,Z4684,Z894,Z894⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6095,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2646,Z7142,Z2646,Z2646⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3780,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨(R u121 Z2096 121),Z6590,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2852,(R (R (R Z7592 u34 34) u85 85) u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4096 u12 12),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1383 91),(R Z5317 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z6852,Z2345,Z2345⟩,⟨(R u128 Z3089 128),Z7784,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z707,Z4468,Z707,Z707⟩,⟨Z1527,Z5661,Z1527,Z1527⟩,⟨Z2511,Z7007,Z2511,Z2511⟩,(R u128 Z3300 128)⟩,⟨⟨Z925,(R Z4909 u12 12),Z925,Z925⟩,⟨Z1817,(R Z6242 u85 85),Z1817,Z1817⟩,⟨Z2686,(R Z7324 u85 85),Z2686,Z2686⟩,Z3517⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3822,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1154 24),Z5104,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6727,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u128 Z2902 128),(R Z7620 u85 85),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u91 Z548 91),Z4180,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),(R Z5380 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2380 u102 102),Z6892,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3143 121),Z7833,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,(R Z4556 u36 36),Z739,Z739⟩,⟨Z1549,(R Z5857 u56 56),Z1549,Z1549⟩,⟨Z2568,Z7057,Z2568,Z2568⟩,Z3317⟩,⟨⟨(R u91 Z971 91),(R Z4937 u12 12),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),Z6382,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),Z7362,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z982 91),(R Z4946 u12 12),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),(R Z6414 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2732 101),Z7368,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z185 72),Z3833,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1193,(R Z5117 u36 36),Z1193,Z1193⟩,⟨(R u44 Z2175 44),(R (R Z6738 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2931 121),(R Z7630 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4253,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1425 91),Z5402,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z6898,Z2388,Z2388⟩,Z3158⟩,⟨⟨Z770,(R (R Z4576 u36 36) u56 56),Z770,Z770⟩,⟨(R u27 Z1559 27),(R (R Z5990 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2582,Z7066,Z2582,Z2582⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u88 88),(R (R Z4998 u12 12) u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1985 101),(R (R Z6537 u34 34) u98 98),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2790,(R Z7498 u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z285 72),Z3876,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5153 u36 36) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6798,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R u57 Z2950 57),(R (R Z7735 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,Z4324,Z666,Z666⟩,⟨(R Z1497 u85 85),Z5452,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2420,Z6954,Z2420,Z2420⟩,(R u128 Z3198 128)⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4640,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨Z1606,(R (R Z6063 u34 34) u98 98),Z1606,Z1606⟩,⟨Z2619,Z7119,Z2619,Z2619⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R Z5028 u12 12),Z1101,Z1101⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6560 u34 34) u98 98),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2833,Z7555,Z2833,Z2833⟩⟩,⟨⟨(R u72 Z383 72),(R Z4064 u12 12),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1356 u74 74),Z5211,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2313 101),Z6837,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7761 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4406 u56 56),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1513,(R (R Z5547 u36 36) u56 56),Z1513,Z1513⟩,⟨(R u44 Z2446 44),(R (R Z6993 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u128 Z3247 128)⟩,⟨⟨Z905,Z4704,Z905,Z905⟩,⟨(R Z1786 u36 36),(R (R Z6130 u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2662,Z7150,Z2662,Z2662⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3792,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R Z5078 u36 36),Z1141,Z1141⟩,⟨Z2112,Z6618,Z2112,Z2112⟩,⟨Z2857,(R Z7599 u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z469 10),(R Z4116 u12 12),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u91 Z1389 91),Z5335,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),Z6860,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3106 57),Z7791,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4500 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1535,(R Z5734 u56 56),Z1535,Z1535⟩,⟨(R u121 Z2532 121),Z7014,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u128 Z3306 128)⟩,⟨⟨Z930,(R Z4914 u12 12),Z930,Z930⟩,⟨(R (R Z1865 u98 98) u108 108),Z6286,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2692,Z7344,Z2692,Z2692⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3599,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1000 24),(R Z4955 u12 12),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1958,(R Z6434 u85 85),Z1958,Z1958⟩,⟨(R Z2748 u85 85),Z7374,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3841,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5125,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2209,Z6744,Z2209,Z2209⟩,⟨(R u121 Z2935 121),(R (R Z7692 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4264,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1429 91),(R Z5413 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2394,(R (R Z6922 u34 34) u98 98),Z2394,Z2394⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z774 u80 80),Z4592,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1571 27),Z5998,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2590 u98 98),Z7087,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R Z5005 u12 12),Z1053,Z1053⟩,⟨(R u101 Z1995 101),(R (R Z6545 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2802 u102 102),(R (R Z7523 u34 34) u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5164,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2955 57),(R (R Z7739 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z671,Z4352,Z671,Z671⟩,⟨Z1501,(R Z5466 u36 36),Z1501,Z1501⟩,⟨Z2430,(R Z6962 u85 85),Z2430,Z2430⟩,Z3204⟩,⟨⟨(R u1 Z842 1),(R Z4659 u56 56),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z6084,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2627,(R (R Z7132 u34 34) u98 98),Z2627,Z2627⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3753,Z88,Z88⟩,⟨Z1105,(R (R Z5038 u12 12) u56 56),Z1105,Z1105⟩,⟨(R u72 Z2056 72),(R (R Z6564 u34 34) u98 98),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2839,(R Z7579 u85 85),Z2839,Z2839⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4080 u12 12),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u27 Z1371 27),(R Z5231 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2322 101),(R (R Z6843 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7770,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4428,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1517,Z5566,Z1517,Z1517⟩,⟨Z2463,(R (R Z6998 u34 34) u98 98),Z2463,Z2463⟩,(R u128 Z3292 128)⟩,⟨⟨Z913,Z4724,Z913,Z913⟩,⟨Z1799,Z6136,Z1799,Z1799⟩,⟨Z2676,Z7165,Z2676,Z2676⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5090,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2129 44),Z6690,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2888,(R Z7606 u85 85),Z2888,Z2888⟩⟩,⟨⟨(R (R u10 Z482 10) u12 12),Z4148,(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨(R u91 Z1393 91),Z5356,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,Z6872,Z2367,Z2367⟩,⟨(R u57 Z3117 57),Z7804,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4520,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1540,(R (R Z5775 u36 36) u56 56),Z1540,Z1540⟩,⟨Z2545,Z7027,Z2545,Z2545⟩,(R u128 Z3310 128)⟩,⟨⟨Z934,(R Z4923 u12 12),Z934,Z934⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z6361 u34 34) u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2696,(R (R Z7353 u34 34) u98 98),Z2696,Z2696⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 Z1007 24),(R (R Z4962 u12 12) u56 56),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u37 Z1962 37),(R (R Z6494 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7388,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3860,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1203 24),(R Z5134 u56 56),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2219 u108 108),Z6770,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2941 121),Z7697,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z640,Z4292,Z640,Z640⟩,⟨Z1467,(R Z5427 u56 56),Z1467,Z1467⟩,⟨Z2404,Z6927,Z2404,Z2404⟩,(R u128 Z3186 128)⟩,⟨⟨(R u16 Z781 16),(R Z4608 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1585 91),Z6016,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,Z7093,Z2594,Z2594⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,(R (R (R Z5017 u12 12) u36 36) u56 56),Z1067,Z1067⟩,⟨(R u101 Z1999 101),(R (R Z6549 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2806,(R (R Z7528 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R Z324 u8 8),Z3886,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨(R u37 Z2287 37),(R Z6814 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2976 121),(R (R Z7745 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4360,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1505,(R Z5490 u56 56),Z1505,Z1505⟩,⟨Z2434,(R Z6967 u85 85),Z2434,Z2434⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z872 65),Z4676,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1659,Z6091,Z1659,Z1659⟩,⟨Z2641,Z7137,Z2641,Z2641⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1109 24),(R (R Z5051 u12 12) u56 56),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u57 Z2076 57),Z6580,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2847,(R (R (R Z7588 u34 34) u85 85) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4088 u12 12),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u91 Z1380 91),(R Z5294 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,⟨(R u44 Z3066 44),Z7774,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z691,(R Z4456 u56 56),Z691,Z691⟩,⟨Z1521,Z5596,Z1521,Z1521⟩,⟨(R (R Z2483 u80 80) u108 108),Z7004,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R u128 Z3297 128)⟩,⟨⟨Z920,(R Z4906 u12 12),Z920,Z920⟩,⟨Z1813,Z6158,Z1813,Z1813⟩,⟨Z2681,(R (R Z7310 u34 34) u98 98),Z2681,Z2681⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3818,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1150 24),Z5095,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6721 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u128 Z2896 128),(R Z7610 u85 85),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u27 Z524 27),Z4172,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1398 27),(R Z5375 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2376 u102 102),Z6879,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3137 121),Z7810,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4544,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1545,Z5801,Z1545,Z1545⟩,⟨Z2556,Z7034,Z2556,Z2556⟩,(R u128 Z3314 128)⟩,⟨⟨(R u27 Z945 27),(R Z4930 u12 12),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1881 37),Z6370,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2706 37),(R (R Z7358 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z4970 u12 12),Z1019,Z1019⟩,⟨(R u37 Z1972 37),(R (R Z6533 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2781,(R (R (R Z7491 u34 34) u85 85) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3868,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5141,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u44 Z2224 44),Z6775,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2945 121),Z7702,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z647,Z4308,Z647,Z647⟩,⟨Z1483,Z5441,Z1483,Z1483⟩,⟨Z2411,(R Z6946 u85 85),Z2411,Z2411⟩,Z3193⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4624,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u91 Z1592 91),(R Z6052 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2606,(R Z7101 u85 85),Z2606,Z2606⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1097 24),(R Z5022 u12 12),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6556 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2828 u56 56),Z7536,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u72 Z334 72),Z3950,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1344,(R Z5189 u56 56),Z1344,Z1344⟩,⟨(R u101 Z2304 101),Z6830,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),(R (R Z7756 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z679,(R Z4382 u36 36),Z679,Z679⟩,⟨Z1509,Z5521,Z1509,Z1509⟩,⟨(R u16 Z2439 16),Z6983,(R u16 Z2439 16),(R u16 Z2439 16)⟩,(R u128 Z3239 128)⟩,⟨⟨Z896,Z4688,Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6114,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,Z7143,Z2647,Z2647⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3784,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,(R Z5069 u56 56),Z1115,Z1115⟩,⟨(R u121 Z2100 121),Z6594,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2853,(R (R (R Z7593 u34 34) u85 85) u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4104 u12 12),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1384 91),(R Z5323 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z6853,Z2348,Z2348⟩,⟨Z3093,Z7785,Z3093,Z3093⟩⟩,⟨⟨Z717,Z4472,Z717,Z717⟩,⟨Z1528,Z5673,Z1528,Z1528⟩,⟨(R u121 Z2516 121),Z7010,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u128 Z3302 128)⟩,⟨⟨Z926,(R Z4910 u12 12),Z926,Z926⟩,⟨Z1850,(R (R Z6254 u34 34) u98 98),Z1850,Z1850⟩,⟨Z2687,(R Z7327 u85 85),Z2687,Z2687⟩,Z3519⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3823,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1156 24),Z5106,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6728,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2908 u88 88),(R Z7621 u85 85),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u91 Z554 91),Z4184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),Z5383,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),Z6893,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3144 121),Z7835,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z761,(R Z4560 u36 36),Z761,Z761⟩,⟨Z1550,(R Z5863 u56 56),Z1550,Z1550⟩,⟨Z2571,(R (R Z7058 u34 34) u98 98),Z2571,Z2571⟩,Z3319⟩,⟨⟨(R u91 Z973 91),(R Z4938 u12 12),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),Z6390,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2716 37),Z7364,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34100 ok34100)
