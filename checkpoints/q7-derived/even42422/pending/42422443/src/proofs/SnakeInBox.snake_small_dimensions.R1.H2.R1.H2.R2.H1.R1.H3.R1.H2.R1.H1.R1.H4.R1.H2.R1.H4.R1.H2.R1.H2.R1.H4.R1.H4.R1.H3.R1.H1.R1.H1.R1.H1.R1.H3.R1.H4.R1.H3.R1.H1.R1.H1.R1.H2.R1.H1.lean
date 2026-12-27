import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 11342766215) (lf 14362935382) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 8265105231896812109908) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859763) (lf 738675007592628250) (lf 1859763) (lf 1859763))) (node (node (lf 110511187370119) (lf 1080971123422527516) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060943) (lf 9371810764144247308312) (lf 61026184060943) (lf 61026184060943)) (node (lf 1966280) (lf 12013748250) (lf 1966280) (lf 1966280)) (node (lf 141304224719037) (lf 8707755005684329529380) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 9150548916650155622428) (lf 1564857) (lf 1564857)) (node (lf 1056865) (lf 90169080578056) (lf 1056865) (lf 1056865)) (lf 9482761497348356702400)) (node (node (lf 855771900802187414) (lf 138549069316126) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557187765) (lf 8264952087519248678956) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307900350637) (lf 891820487754694724) (lf 130307900350637) (lf 130307900350637)) (lf 3293509))) (node (node (node (lf 1204359) (lf 13087653934) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 139652339056726) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459221260487139394) (lf 9372081014206750490710) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712114357) (lf 10335535130) (lf 16712114357) (lf 16712114357))) (node (node (lf 94568470126730) (lf 783718703467708456) (lf 94568470126730) (lf 94568470126730)) (node (lf 1450033) (lf 6346436651858344083484) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1071964475467087940) (lf 1761367) (lf 1761367)) (node (lf 1153061709118619886) (lf 11811930160) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 32437673631771) (lf 1117024658312331376) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 9372080982320913285148) (lf 3825639465) (lf 3825639465)) (node (lf 13134604257418382426148) (lf 8781541966586139164680) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3326223)) (node (node (lf 106113677910169) (lf 95669054717996) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 9298167914032467279916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 110621361578709332299202606) (lf 15973056622) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3244381))) (node (node (node (lf 11074084997) (lf 16107266160) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965370924) (lf 8486204919017992585240) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127007083520135) (lf 16577003528) (lf 127007083520135) (lf 127007083520135)) (node (lf 13872528070710259515448) (lf 96767761055776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269907) (lf 1080959577409585198) (lf 1269907) (lf 1269907)) (node (lf 106114751783081) (lf 8264916049926136627228) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120868889) (lf 792710509358350344) (lf 8120868889) (lf 8120868889)) (node (lf 70926889590881) (lf 9445624786226239815748) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8043618172539877081226) (lf 116558433779736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9150449853405299277976) (lf 8855247895680004816936) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 131407143526599) (lf 10335911962) (lf 131407143526599) (lf 131407143526599)) (lf 3162411)) (node (node (lf 1017911383462019235) (lf 13423198254) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 9150666023434607001652) (lf 12953575583) (lf 12953575583)) (node (lf 1657395039200723052) (lf 87970459942926) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 1116999920173121560) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 7822194189957278826520) (lf 103915728511117) (lf 103915728511117)) (node (lf 1486246157188972610) (lf 12013633630) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 17114816731) (lf 1062937480238186528) (lf 17114816731) (lf 17114816731))) (node (node (lf 14295670941) (lf 1080971125838446656) (lf 14295670941) (lf 14295670941)) (node (lf 11363464596172608782372) (lf 7822257242551085383708) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1567320846489042972) (lf 8781289765007005958152) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 141304358772929) (lf 130857722298476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 846764701413228684) (lf 123155772080156) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064504365) (lf 8855392010868080934952) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040943843) (lf 90169349488676) (lf 16040943843) (lf 16040943843)) (lf 3408183)) (node (node (lf 125905424130181) (lf 13423296570) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 9150593972437638709312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 958563) (lf 8781496933888400261134) (lf 958563) (lf 958563)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 3539327) (lf 286727) (lf 286727)) (node (lf 11745419399) (lf 117661971955796) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 9298185950421209350228) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8389599349) (lf 792718203121172506) (lf 8389599349) (lf 8389599349))) (node (node (lf 756688309476966532) (lf 774706006654812190) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403519221927) (lf 7896161310237346398232) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 882803944261713956) (lf 14430150867) (lf 14430150867)) (node (lf 9445872513900345131196) (lf 130852890460196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7895918115861830975622) (lf 1008923977362178134) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 9298167905236374257692) (lf 1564851) (lf 1564851)) (node (lf 17248821409) (lf 96766150443016) (lf 17248821409) (lf 17248821409)) (lf 3383707)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 9297996777246626889772) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104396091565) (lf 1071964472849842244) (lf 139104396091565) (lf 139104396091565)) (lf 3227975))) (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (node (lf 97318121808009) (lf 136354743648356) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 9298276029010826690656) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547861) (lf 130852219371546) (lf 16443547861) (lf 16443547861))) (node (node (lf 1216014783430647814) (lf 1080971124227833896) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62125695688745) (lf 8264898035527627112476) (lf 62125695688745) (lf 62125695688745)) (node (lf 135254360342726) (lf 2023518) (lf 135254360342726) (lf 135254360342726)) (node (lf 1148555360443678910) (lf 130853695766576) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10404369013426366930962) (lf 1144046259834699888) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120705081) (lf 8264979101420431556638) (lf 8120705081) (lf 8120705081)) (node (lf 134706081079493) (lf 129751499767816) (lf 134706081079493) (lf 134706081079493)) (lf 3293467)) (node (node (lf 123705863938201) (lf 13423181868) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808193998979228) (lf 9297996778346138517550) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140203907735727) (lf 1153052355886841966) (lf 140203907735727) (lf 140203907735727)) (lf 3162463))) (node (node (node (lf 13221601413) (lf 16912572540) (lf 13221601413) (lf 13221601413)) (node (lf 4094042157) (lf 6862900447727854010392) (lf 4094042157) (lf 4094042157)) (node (lf 1035937878814244998) (lf 98417029251104) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153058410315284664) (lf 846764697184600096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147957907) (lf 1026927929504596020) (lf 12147957907) (lf 12147957907)) (node (lf 132504104607917) (lf 9150359765465805717532) (lf 132504104607917) (lf 132504104607917)) (node (lf 778331) (lf 76974941519880) (lf 778331) (lf 778331)) (node (lf 70926889394241) (lf 129755526299716) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 4093878299) (lf 131951596797976) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 7822284270745919422504) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108012517094375590) (lf 792721504743063584) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309867)) (node (node (lf 88253503491431971867082756) (lf 138550143057966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 1135017069743407162) (lf 17114325179) (lf 17114325179)) (node (lf 141303419363565) (lf 6936714440123032567822) (lf 141303419363565) (lf 141303419363565)) (lf 3342701))) (node (node (node (lf 13355835527) (lf 878296495806578716) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 9150359763266782461976) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794187) (lf 129754385711212) (lf 1794187) (lf 1794187)) (node (lf 9372081034554964132026) (lf 140748226822176) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 954862087250788484) (lf 1135014321366990912) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 103916265447589) (lf 9150422815860589019164) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 693629115714191368) (lf 53332690001951) (lf 53332690001951)) (lf 141304224686305)) (node (node (lf 52229017165847) (lf 138548935098396) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 8265105207707556298792) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727060930661) (lf 846773496364630064) (lf 68727060930661) (lf 68727060930661)) (lf 3440955)) (node (node (lf 6641602578041397330052) (lf 131953878499386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 9150666030031676768320) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056437) (lf 891790797853736974) (lf 2056437) (lf 2056437)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 13087506460) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 9298239993616737894484) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8389566549) (lf 103364428267546) (lf 8389566549) (lf 8389566549))) (node (node (lf 900812294652502150) (lf 864777999202385950) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 9150548914451132366872) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 16577331248) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609204256956) (lf 103365904662576) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10268893321) (lf 1080987068958376032) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 9371972895929856196636) (lf 1564823) (lf 1564823)) (node (lf 15772459235) (lf 7305757404690416893960) (lf 15772459235) (lf 15772459235)) (lf 3260681)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557073053) (lf 1117002670294368300) (lf 106115557073053) (lf 106115557073053)) (node (lf 1135039063399415980) (lf 1062958373106712646) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3195211))) (node (node (node (lf 1597603) (lf 14228217940) (lf 1597603) (lf 1597603)) (node (lf 828759099802173604) (lf 138554572243056) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026930679425286276) (lf 9150666049822886068324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1040503) (lf 6936714450018637217824) (lf 1040503) (lf 1040503))) (node (node (lf 783713206178758790) (lf 837764098019508268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446957) (lf 9297915703657241051164) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272597) (lf 15973376110) (lf 6510272597) (lf 6510272597)) (node (lf 70927023841377) (lf 8781532987974186729532) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 120409073885339) (lf 1144050657881211000) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 9298194927933650157598) (lf 12416622745) (lf 12416622745)) (node (lf 1099008066820260036) (lf 882783601685987342) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244321)) (node (node (lf 1008911880453079196) (lf 125355869110316) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 9372080992216517935150) (lf 4362592287) (lf 4362592287)) (node (lf 1080995317913796782) (lf 84671925010446) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3318163))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 9371657641756916432920) (lf 7315365933) (lf 7315365933)) (node (lf 13490512009) (lf 96766418903088) (lf 13490512009) (lf 13490512009)) (node (lf 8523849851) (lf 107762877497376) (lf 8523849851) (lf 8523849851))) (node (node (lf 14295670931) (lf 109964250529850) (lf 14295670931) (lf 14295670931)) (node (lf 1080969475564880040) (lf 8855220867485170778140) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846119067) (lf 1152998479548645384) (lf 16846119067) (lf 16846119067)) (node (lf 70926084087873) (lf 1062958370959114310) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 103914654638235) (lf 86871887822876) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 954873083440300072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449976939) (lf 87970326233120) (lf 7449976939) (lf 7449976939)) (lf 3309873)) (node (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (node (lf 9371810785588751483038) (lf 9298113878533520130106) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141303419363505) (lf 6936768483318561112078) (lf 141303419363505) (lf 141303419363505)) (lf 3309935))) (node (node (node (lf 1122313) (lf 954848892238331932) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025444) (lf 7084333434206809341976) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449731143) (lf 806232303759261710) (lf 7449731143) (lf 7449731143)) (node (lf 8658067517) (lf 792723700679311396) (lf 8658067517) (lf 8658067517))) (node (node (lf 2080579607) (lf 117661167542358) (lf 2080579607) (lf 2080579607)) (node (lf 12685058213) (lf 9298023790048298139676) (lf 12685058213) (lf 12685058213)) (node (lf 105784551419033653416149022) (lf 6051252706886319079432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141303956250817)) (node (node (lf 88521357615247) (lf 95668115193886) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 9298167911833444024360) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429734148749317144620) (lf 11812306992) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 963886881912307796) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056439) (lf 140747018862606) (lf 2056439) (lf 2056439)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 123159664394326) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630403) (lf 9372081013107238862932) (lf 1630403) (lf 1630403)) (node (lf 7852433461) (lf 8781532969282489057306) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269899) (lf 1116979578335592478) (lf 1269899) (lf 1269899)) (node (lf 1071953480082833550) (lf 8264852999531353325596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 696389) (lf 16577429564) (lf 696389) (lf 696389)) (node (lf 115457138711704186634616894) (lf 8781532981377116962864) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416393353) (lf 1080989267981631588) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 9298239962830412316700) (lf 2023575) (lf 2023575)) (node (lf 15772442787) (lf 107761266884616) (lf 15772442787) (lf 15772442787)) (lf 3211535)) (node (node (lf 10625756967207516209176) (lf 131952670539816) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971885) (lf 9150539918246993887276) (lf 139100905971885) (lf 139100905971885)) (node (lf 69826572574823) (lf 129751768203358) (lf 69826572574823) (lf 69826572574823)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (node (lf 828759099802157192) (lf 139654889193596) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12027736550504854511682) (lf 9372063014101892137072) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2089207) (lf 90170691190816) (lf 2089207) (lf 2089207))) (node (node (lf 783713206178758790) (lf 1035935128222482476) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11216124835161333678124) (lf 6862963500321660567580) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272537) (lf 1071986461069115443) (lf 6510272537) (lf 6510272537)) (node (lf 70927023808577) (lf 129754989428796) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6862900449933387776138) (lf 92369177608216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 7822194198753371848744) (lf 16711688377) (lf 16711688377)) (node (lf 9003074083391570215076) (lf 846761401736724506) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861)) (node (node (lf 303139) (lf 139649520484396) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 8265006135112823734324) (lf 8523341883) (lf 8523341883)) (node (lf 1974385) (lf 6936696425724523053070) (lf 1974385) (lf 1974385)) (lf 3408231))) (node (node (node (lf 4764803079) (lf 954870333587488792) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 7895963151853741735960) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 135802303643708) (lf 876623) (lf 876623)) (node (lf 16980599019) (lf 108862389141536) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147957893) (lf 109964250579008) (lf 12147957893) (lf 12147957893)) (node (lf 1482931) (lf 7084360458003596869660) (lf 1482931) (lf 1482931)) (node (lf 8389402653) (lf 6493893499862860808200) (lf 8389402653) (lf 8389402653)) (node (lf 141304359002305) (lf 15838576734) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10805813389) (lf 105563585773596) (lf 10805813389) (lf 10805813389)) (node (lf 35738222026805) (lf 1144024267790204968) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007723) (lf 1153009474933358624) (lf 1007723) (lf 1007723)) (lf 3424565)) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 9298276008120105762874) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175177905) (lf 96766553096206) (lf 16175177905) (lf 16175177905)) (lf 3457393))) (node (node (node (lf 9740061028098481635332) (lf 1008892087766876188) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709976289488437388) (lf 9371783742546483036184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731087) (lf 1071955127135223822) (lf 7449731087) (lf 7449731087)) (node (lf 141304224768237) (lf 8781496945983028166692) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10671562903) (lf 136352865214584) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 8412670146501176623132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838175) (lf 87970057289736) (lf 8657838175) (lf 8657838175)) (lf 9482770506747171700928)) (node (node (lf 87421577519247) (lf 117658348077086) (lf 87421577519247) (lf 87421577519247)) (node (lf 33538661785629) (lf 9298275998224501112872) (lf 33538661785629) (lf 33538661785629)) (node (lf 132507057873125) (lf 882808890453426236) (lf 132507057873125) (lf 132507057873125)) (lf 3178821)) (node (node (lf 6912548903) (lf 131954281152576) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728441) (lf 1117010368754810966) (lf 141300197728441) (lf 141300197728441)) (node (lf 2056419) (lf 720660609083113498) (lf 2056419) (lf 2056419)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 16644636792) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 9150548947436481200212) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728691) (lf 90170288537626) (lf 1728691) (lf 1728691))) (node (node (lf 110511187370117) (lf 1116978478823964700) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154436111) (lf 963880281621315608) (lf 3154436111) (lf 3154436111)) (node (lf 1966304) (lf 12013797408) (lf 1966304) (lf 1966304)) (node (lf 141304224653501) (lf 11006623780) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671546503) (lf 1080980471888609364) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 9371909845535072895004) (lf 1515687) (lf 1515687)) (node (lf 794657) (lf 7231916385199915925512) (lf 794657) (lf 794657)) (lf 3293443)) (node (node (lf 855771900802187406) (lf 139648580960286) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139101174472891) (lf 9297969755648862617644) (lf 139101174472891) (lf 139101174472891)) (node (lf 139104127639725) (lf 107761535533124) (lf 139104127639725) (lf 139104127639725)) (lf 3342661))) (node (node (node (lf 1335431) (lf 12080734260) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 136354475212896) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459212463387459588) (lf 9298185957018279116896) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16980549861) (lf 1062934181703303194) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 109964250382376) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 6420223628153316507676) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054867) (lf 13289021510) (lf 6376054867) (lf 6376054867)) (node (lf 9445881521099734106302) (lf 1062946276331208752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10404224882845128286226) (lf 1117024662070427760) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 900812295054360606) (lf 8120639541) (lf 8120639541)) (node (lf 130307497681093) (lf 9127575560) (lf 130307497681093) (lf 130307497681093)) (lf 3162395)) (node (node (lf 123705863954585) (lf 98967589650476) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697948) (lf 9372080991117006307372) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 132507192090799) (lf 17181016192) (lf 132507192090799) (lf 132507192090799)) (lf 3277149))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965354530) (lf 8855139800492854706200) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127008023044231) (lf 1062947927477813256) (lf 127008023044231) (lf 127008023044231)) (node (lf 141303956283577) (lf 8707655924293503942688) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1728659) (lf 1080971124630487086) (lf 1728659) (lf 1728659)) (node (lf 132504104607919) (lf 8412490002516081475612) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967193) (lf 846753704886894600) (lf 8120967193) (lf 8120967193)) (node (lf 70926889590849) (lf 13154107460) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 7822257249148155150376) (lf 1531963) (lf 1531963)) (node (lf 131407143297191) (lf 1062934183850901530) (lf 131407143297191) (lf 131407143297191)) (lf 3195179)) (node (node (lf 1351717) (lf 123156980039726) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 9372026952319524274228) (lf 17114341567) (lf 17114341567)) (node (lf 13577380161132323242032) (lf 8707583856803861233678) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 711654512359882780) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 7895981166252251250712) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794243) (lf 16577036382) (lf 1794243) (lf 1794243)) (node (lf 17114816699) (lf 1071944679627145248) (lf 17114816699) (lf 17114816699))) (node (node (lf 810733705035399300) (lf 1116998270033264704) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 93091568025198314593337380) (lf 8264979100320919928860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1567320846086340636) (lf 6051225685288554807304) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 141304224751857)) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 9150539916047970631720) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846282987) (lf 11007000612) (lf 16846282987) (lf 16846282987)) (lf 3522871)) (node (node (lf 99517413499013) (lf 116560715481146) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288176160) (lf 9298167925027583557696) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1007715) (lf 882783598598979598) (lf 1007715) (lf 1007715)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 10201686040) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 123159530176596) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 9150621005030519259220) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121131109) (lf 96767358402586) (lf 8121131109) (lf 8121131109))) (node (node (lf 900803497552822404) (lf 783713205909569566) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015240155279) (lf 8265096191712208519192) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 12013830180) (lf 14698586323) (lf 14698586323)) (node (lf 1153060609606975676) (lf 140748495257636) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1253401) (lf 1080981571400237142) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 9371954881531346681884) (lf 1466535) (lf 1466535)) (node (lf 17181712544) (lf 8707655911099364409352) (lf 17181712544) (lf 17181712544)) (lf 3178761)) (node (node (lf 35736342749213) (lf 102265856147496) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 8265006130714777223212) (lf 106115557138605) (lf 106115557138605)) (node (lf 139104127590573) (lf 1153029266142658628) (lf 139104127590573) (lf 139104127590573)) (lf 3260743))) (node (node (node (lf 1597579) (lf 12886040640) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 138553766936676) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 9372063005305799114848) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547829) (lf 140747824168986) (lf 16443547829) (lf 16443547829))) (node (node (lf 1216014783430770703) (lf 783720902490964012) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 62126769446959) (lf 8412471988117571960860) (lf 62126769446959) (lf 62126769446959)) (node (lf 135254360342678) (lf 140754065293406) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105473) (lf 140749300564016) (lf 2105473) (lf 2105473))) (node (node (lf 87421711769747) (lf 1135043454868357240) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 8412670147600688250910) (lf 8120639529) (lf 8120639529)) (node (lf 134706081079461) (lf 130851011411976) (lf 134706081079461) (lf 134706081079461)) (lf 3326235)) (node (node (lf 123708011454621) (lf 116559775957036) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 9298023799943902789678) (lf 1564735) (lf 1564735)) (node (lf 131407411994799) (lf 6493947546356924235790) (lf 131407411994799) (lf 131407411994799)) (lf 3211615))) (node (node (node (lf 1351813) (lf 16912449603) (lf 1351813) (lf 1351813)) (node (lf 7315267629) (lf 7084261376612771282968) (lf 7315267629) (lf 7315267629)) (node (lf 1035945575395639430) (lf 135800424595488) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905708437688) (lf 103364830920736) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14295441555) (lf 1080971125033140276) (lf 14295441555) (lf 14295441555)) (node (lf 132504104607913) (lf 9297933718055750565916) (lf 132504104607913) (lf 132504104607913)) (node (lf 745499) (lf 9396355080) (lf 745499) (lf 745499)) (node (lf 70926621089889) (lf 140750642741316) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 4093911069) (lf 136349643374616) (lf 4093911069) (lf 4093911069)) (node (lf 138001394393243) (lf 7896071247040891846696) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108016365720617126) (lf 846764700271607840) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326251)) (node (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 8412670162993851039802) (lf 12819226783) (lf 12819226783)) (node (lf 16175194349) (lf 738668410522861582) (lf 16175194349) (lf 16175194349)) (lf 3211631))) (node (node (node (lf 13355901063) (lf 837755301926486044) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 9297933715856727310360) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925259) (lf 130853897338990) (lf 1925259) (lf 1925259)) (node (lf 2072701) (lf 8781713116566119088160) (lf 2072701) (lf 2072701))) (node (node (lf 954862087519223940) (lf 1144019867797536832) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12685090997) (lf 9297996768450533867548) (lf 12685090997) (lf 12685090997)) (node (lf 69825498701855) (lf 84671522357256) (lf 69825498701855) (lf 69825498701855)) (lf 141304224686273)) (node (node (lf 52229017165839) (lf 139648446742556) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860061) (lf 8855401018067335692328) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930605) (lf 882802293383659568) (lf 68727060930605) (lf 68727060930605)) (lf 3522875)) (node (node (lf 8412526040113757855906) (lf 136351925076026) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 9298239982621621616704) (lf 106115691421857) (lf 106115691421857)) (node (lf 2007267) (lf 8781541969884674048014) (lf 2007267) (lf 2007267)) (lf 3473785)))) (node (node (node (node (lf 9518817198302440767492) (lf 10604339230) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 136353669906516) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 9372026969911710318676) (lf 565315) (lf 565315)) (node (lf 8389566517) (lf 8781496940485470027802) (lf 8389566517) (lf 8389566517))) (node (node (lf 900812294652502148) (lf 1008893187278503966) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 9150593950447406153752) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 1112518862144634928) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 882802290296651824) (lf 2089087) (lf 2089087))) (node (node (lf 88520954929289) (lf 1117015865977405536) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023615) (lf 9150620974244193681436) (lf 2023615) (lf 2023615)) (node (lf 15369789603) (lf 103363220307976) (lf 15369789603) (lf 15369789603)) (lf 3293449)) (node (node (lf 10625756950164884652056) (lf 117659019165736) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472877) (lf 7896161321232462676012) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135037413930598572) (lf 1071965572361470022) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 14228676692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792726454291169416) (lf 139654083887216) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412670170696942895236) (lf 9372063007504822370404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974951) (lf 7231862355198526914592) (lf 974951) (lf 974951))) (node (node (lf 86871016292486) (lf 878304193461829676) (lf 86871016292486) (lf 86871016292486)) (node (lf 62126769446953) (lf 9371702679952213475356) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885333) (lf 16577839214) (lf 8120885333) (lf 8120885333)) (node (lf 70927023841345) (lf 108864268189756) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 102815008776339) (lf 1144052853146370172) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 9298239963929923944478) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260004) (lf 9530605582) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277089)) (node (node (lf 1008911880453079192) (lf 131952938975276) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 7084387492795500675124) (lf 8523358271) (lf 8523358271)) (node (lf 1144046262788374702) (lf 8781343811501069385742) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3342687))) (node (node (node (lf 1006706695) (lf 702645114081869848) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350181) (lf 6346436649659320827928) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490495625) (lf 96766419460144) (lf 13490495625) (lf 13490495625)) (node (lf 8389615675) (lf 8707745996286051516448) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537345157) (lf 1080971125435793466) (lf 10537345157) (lf 10537345157)) (node (lf 1080969475564863656) (lf 9150368772665060474908) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 137453652033690) (lf 5682236760618164142088) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304359002361) (lf 129755660517446) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10537361549) (lf 92369446043676) (lf 10537361549) (lf 10537361549)) (node (lf 1126003273486450842) (lf 963880282695057448) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 893035) (lf 10738565152) (lf 893035) (lf 893035)) (lf 3326257)) (node (node (lf 125905424130211) (lf 125356405981236) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 9150620990736868098106) (lf 1581121) (lf 1581121)) (node (lf 16175194289) (lf 7231916388498450808846) (lf 16175194289) (lf 16175194289)) (lf 3342703))) (node (node (node (lf 9740061028098481635332) (lf 954870333855924252) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062946280693858444) (lf 7822203197156533583896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302181903) (lf 806241099852414990) (lf 5302181903) (lf 5302181903)) (node (lf 8389566525) (lf 96768029491236) (lf 8389566525) (lf 8389566525))) (node (node (lf 5838675991) (lf 125357748936804) (lf 5838675991) (lf 5838675991)) (node (lf 134702859460773) (lf 1026930676673052700) (lf 134702859460773) (lf 134702859460773)) (node (lf 105785658228184424664121374) (lf 6493974564656153624584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141303956119745)) (node (node (lf 105014166282395) (lf 105563719991326) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221912093) (lf 9371954888128416448552) (lf 35738221912093) (lf 35738221912093)) (node (lf 13429788193594314407980) (lf 1062946278478807088) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440961)) (node (node (lf 8412526040113757855876) (lf 117660629778496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744801) (lf 1026937276695609428) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023651) (lf 6493974574551758274586) (lf 2023651) (lf 2023651)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 11543863340) (lf 1335429) (lf 1335429)) (node (lf 10920724715757726105608) (lf 131955757547606) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1728707) (lf 9150593984532266614870) (lf 1728707) (lf 1728707)) (node (lf 16980582645) (lf 891797394923503642) (lf 16980582645) (lf 16980582645))) (node (node (lf 774704907278172292) (lf 1134993976845107230) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176731410574) (lf 8412426952121298173980) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916741) (lf 891820490371940420) (lf 14295916741) (lf 14295916741)) (node (lf 141304358985967) (lf 108863462883376) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 101715631349897) (lf 1117018065000661092) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 9372026939125384740892) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8634112179769926238370) (lf 8707745983091911983112) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244303)) (node (node (lf 88521357631641) (lf 136350717116456) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 9298113870836938735660) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129856897071) (lf 130851279847518) (lf 62129856897071) (lf 62129856897071)) (lf 3277145))) (node (node (node (lf 4630814725) (lf 15301959780) (lf 4630814725) (lf 4630814725)) (node (lf 3959808045) (lf 5829873772398985314328) (lf 3959808045) (lf 3959808045)) (node (lf 12027664488512300269574) (lf 9372081028500401651824) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023655) (lf 8707601881097975398432) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 1080958477897957420) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 7084324429206577840156) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120885273) (lf 639588122027474952) (lf 8120885273) (lf 8120885273)) (node (lf 70927023743041) (lf 130854501072956) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8043492070650799079562) (lf 94568200896536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416524441) (lf 7822203205952626606120) (lf 12416524441) (lf 12416524441)) (node (lf 1099008066820014244) (lf 882790198755754010) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375401)) (node (node (lf 11208532131) (lf 98967723868206) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 9298023803242437673012) (lf 8523341871) (lf 8523341871)) (node (lf 62129856946225) (lf 7231844330904412749838) (lf 62129856946225) (lf 62129856946225)) (lf 3424615))) (node (node (node (lf 4764852231) (lf 963877532842246168) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 8264898033328603856920) (lf 103915728511141) (lf 103915728511141)) (node (lf 745539) (lf 107764153155652) (lf 745539) (lf 745539)) (node (lf 16980599003) (lf 8707755003485306273824) (lf 16980599003) (lf 16980599003))) (node (node (lf 14295441541) (lf 1008913531800387648) (lf 14295441541) (lf 14295441541)) (node (lf 1532083) (lf 9297969746852769595420) (lf 1532083) (lf 1532083)) (node (lf 8389304349) (lf 6936615357632695353352) (lf 8389304349) (lf 8389304349)) (node (lf 141304358969569) (lf 15972810846) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12684894365) (lf 13423050780) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026797) (lf 7896161319033439420456) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040960235) (lf 792723703766319140) (lf 16040960235) (lf 16040960235)) (lf 3473717)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737953509409) (lf 9372062984415078187066) (lf 35737953509409) (lf 35737953509409)) (node (lf 17248952497) (lf 8781442890692871716878) (lf 17248952497) (lf 17248952497)) (lf 3482023))) (node (node (node (lf 1188972293469052934) (lf 1008913529384468508) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 16175079625) (lf 1112485875318915098) (lf 16175079625) (lf 16175079625)) (node (lf 141304224768189) (lf 107763145932836) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10268893319) (lf 138551888470140) (lf 10268893319) (lf 10268893319)) (node (lf 516135) (lf 9150539909450900865052) (lf 516135) (lf 516135)) (node (lf 6510338081) (lf 8707583853505326350344) (lf 6510338081) (lf 6510338081)) (lf 9482770506747171569856)) (node (node (lf 105014032031887) (lf 123155906297886) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810925) (lf 9372080988917983051816) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104396091627) (lf 891816089708183612) (lf 139104396091627) (lf 139104396091627)) (lf 3195205)) (node (node (lf 6912598055) (lf 136352327729216) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 1144031966519083094) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056403) (lf 87971265249306) (lf 2056403) (lf 2056403)) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 16913072252) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 8412724220483030745172) (lf 141300197630113) (lf 141300197630113)) (node (lf 9224480056518695862450) (lf 6936768489915630878746) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 110512261111941) (lf 1116999920441557020) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 1008916277895102488) (lf 7449468943) (lf 7449468943)) (node (lf 16107962568) (lf 16577200160) (lf 16107962568) (lf 16107962568)) (node (lf 139104664527037) (lf 1071946878650400804) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429708439) (lf 1135023663659057236) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 8412724189696705167388) (lf 1515671) (lf 1515671)) (node (lf 8657838113) (lf 7305703361494888349704) (lf 8657838113) (lf 8657838113)) (lf 3318163)) (node (node (lf 855771900802154638) (lf 94569274638376) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916399665325) (lf 7084387488397454164012) (lf 103916399665325) (lf 103916399665325)) (node (lf 139104396091621) (lf 13154484292) (lf 139104396091621) (lf 139104396091621)) (lf 3162439))) (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 138553498501216) (lf 97318121824393) (lf 97318121824393)) (node (lf 1459221259480481796) (lf 9150666047623862812768) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980549845) (lf 1071941381092261914) (lf 16980549845) (lf 16980549845))) (node (node (lf 1215997190170861574) (lf 1008913530189774888) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62125695688749) (lf 6862945485923151052828) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376054855) (lf 16577511494) (lf 6376054855) (lf 6376054855)) (node (lf 1153061709118619838) (lf 1071953475720167472) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10404368998033204142098) (lf 1135039056821846128) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543145) (lf 9297942726354516951070) (lf 4362543145) (lf 4362543145)) (node (lf 130307497681061) (lf 1062924286098653192) (lf 130307497681061) (lf 130307497681061)) (lf 3195163)) (node (node (lf 123708011454623) (lf 102266124582956) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 7084360467899201519662) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140203907735783) (lf 1071986463082397804) (lf 140203907735783) (lf 140203907735783)) (lf 3293533))) (node (node (node (lf 1155205) (lf 16644137080) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 9297861658262689251352) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 98416626597914) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140754200477940) (lf 7231970441589584003104) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161240211) (lf 109964250480692) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 8486276978811053899804) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549291054145634328) (lf 882782501905924104) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70926889525345) (lf 1062957271447486532) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 33537319477275) (lf 123155503644696) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124059) (lf 9297996775047603634216) (lf 4094124059) (lf 4094124059)) (node (lf 1108016365720846534) (lf 1071941383105658906) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244331)) (node (node (lf 55528357437477) (lf 131953073193006) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 9298023806540972556346) (lf 12819325103) (lf 12819325103)) (node (lf 1657386792662171696) (lf 8781370833098833657870) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3260781))) (node (node (node (lf 10134610055) (lf 756690508633669660) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 8412490000317058220056) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925315) (lf 1466508) (lf 1925315) (lf 1925315)) (node (lf 16846250171) (lf 129753110380576) (lf 16846250171) (lf 16846250171))) (node (node (lf 954848893111255172) (lf 1116999922857476160) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11363716799950966136882) (lf 8412553052910864777244) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1567320846488993820) (lf 6493947543058389352456) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 141304224751841)) (node (node (lf 18144022454287) (lf 131951865233436) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 9298113868637915480104) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126030764565946594) (lf 1062939681409040420) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3359035)) (node (node (lf 125906229502117) (lf 123157785346106) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268019740704) (lf 9371954901322555981888) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 111830139851395718072385586) (lf 107761669537806) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 13087473688) (lf 286739) (lf 286739)) (node (lf 15503515783) (lf 125358553464916) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 9298194957620464107604) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121131093) (lf 8707655920994969059354) (lf 8121131093) (lf 8121131093))) (node (node (lf 900812293645844612) (lf 810734803673841694) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458762415) (lf 9150539907251877609496) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 16577232932) (lf 14295916691) (lf 14295916691)) (node (lf 1153060609606910140) (lf 7231970450385677025328) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2214797321) (lf 1117010368419266646) (lf 2214797321) (lf 2214797321)) (node (lf 1466519) (lf 9150611967044938924060) (lf 1466519) (lf 1466519)) (node (lf 6913040483) (lf 8781442887394336833544) (lf 6913040483) (lf 6913040483)) (lf 3211529)) (node (node (lf 35736342749209) (lf 105564391079976) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138589) (lf 9298023798844391161900) (lf 106115557138589) (lf 106115557138589)) (node (lf 1135039063399416036) (lf 108861047160902) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342663))) (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 138553901154406) (lf 101716705222793) (lf 101716705222793)) (node (lf 125907571875973) (lf 9372081019704308629600) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443416757) (lf 8781713113267584204826) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961593105864873598982) (lf 878297596391964716) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35737416605737) (lf 8486258964412544385052) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 15839158380) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70927023841401) (lf 8781713125362212110384) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 102815008792731) (lf 1135043458626453624) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 8855392005370522796062) (lf 12953526453) (lf 12953526453)) (node (lf 130307497435301) (lf 8781713103371979554824) (lf 130307497435301) (lf 130307497435301)) (lf 3178785)) (node (node (lf 123708011454617) (lf 117659287601196) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9150539919346505515054) (lf 4362592315) (lf 4362592315)) (node (lf 140203773452463) (lf 6936669404126758780942) (lf 140203773452463) (lf 140203773452463)) (lf 3244383))) (node (node (node (lf 1613957) (lf 16913031292) (lf 1613957) (lf 1613957)) (node (lf 4094009381) (lf 8486213926217247342616) (lf 4094009381) (lf 4094009381)) (node (lf 13490512069) (lf 98417297686564) (lf 13490512069) (lf 13490512069)) (node (lf 140754200477880) (lf 7305793446681575456800) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12147990675) (lf 1116999922052169780) (lf 12147990675) (lf 12147990675)) (node (lf 1080961229026328744) (lf 9371720694350722990108) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6376087579) (lf 1062926487001071624) (lf 6376087579) (lf 6376087579)) (node (lf 70926621089857) (lf 8781713136357328388164) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10805813403) (lf 138548666662936) (lf 10805813403) (lf 10805813403)) (node (lf 855787295844221082) (lf 8265006128515753967656) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076870067985174806694) (lf 882793497290637344) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801)) (node (node (lf 88255274414894044026257412) (lf 105565196386356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 8855392020763685584954) (lf 17114325167) (lf 17114325167)) (node (lf 132507192107185) (lf 90169483231246) (lf 132507192107185) (lf 132507192107185)) (lf 3260783))) (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 6641611576436974796824) (lf 130304812884109) (lf 130304812884109)) (node (lf 128657491771530) (lf 135805659086958) (lf 128657491771530) (lf 128657491771530)) (node (lf 70926889607277) (lf 9445795903220870905888) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 954862087519273092) (lf 1144021520621748288) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622757) (lf 9371783744745506291740) (lf 12416622757) (lf 12416622757)) (node (lf 69825364418591) (lf 8707556831907562078216) (lf 69825364418591) (lf 69825364418591)) (lf 141304224555201)) (node (node (lf 52228882915351) (lf 92369580261406) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738221977645) (lf 9150548923247225389096) (lf 35738221977645) (lf 35738221977645)) (node (lf 68726792429613) (lf 891809492638416944) (lf 68726792429613) (lf 68726792429613)) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 138550948364346) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 9298276011418640646208) (lf 141300197744829) (lf 141300197744829)) (node (lf 2007251) (lf 129751902421006) (lf 2007251) (lf 2007251)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 11275427880) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 138552693194836) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 9298276022413756923988) (lf 581699) (lf 581699)) (node (lf 7852564565) (lf 882790195668746266) (lf 7852564565) (lf 7852564565))) (node (node (lf 1155211) (lf 1080950781316562974) (lf 1155211) (lf 1155211)) (node (lf 855780697969049742) (lf 6862900449926877265948) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8043744303020015894674) (lf 1071955129416925232) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70927023726687) (lf 107763951239216) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10805780617) (lf 1135030264486920288) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 9298194926834138529820) (lf 1368215) (lf 1368215)) (node (lf 15772475619) (lf 8781496930589865377800) (lf 15772475619) (lf 15772475619)) (lf 3326217)) (node (node (lf 10625756967207516225564) (lf 123156577386536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 8265096202707324796972) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135039063399366828) (lf 1153030365654286406) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3260747))) (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 138555109113976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026937276495052932) (lf 9298276032309361573990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974935) (lf 7305649331493499338784) (lf 974935) (lf 974935))) (node (node (lf 95667109314694) (lf 864785695783780396) (lf 95667109314694) (lf 95667109314694)) (node (lf 91882494649641645491191848) (lf 6420241642551826022428) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5839167513) (lf 17181335680) (lf 5839167513) (lf 5839167513)) (node (lf 70927023808625) (lf 8781541995173441486908) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 120407194820755) (lf 1144052856904466556) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526441) (lf 9372080983420424912926) (lf 12953526441) (lf 12953526441)) (node (lf 1062975421309026468) (lf 720660612170121242) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326241)) (node (node (lf 1008911880453062808) (lf 136350985551916) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 8855274923874838855732) (lf 4228341807) (lf 4228341807)) (node (lf 1144046262788341934) (lf 6051252710184853962766) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3457381))) (node (node (node (lf 1543577607) (lf 774702708119928856) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416805) (lf 900812294651707416) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514207752328) (lf 135801498337328) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523833403) (lf 8781532972581023940640) (lf 8523833403) (lf 8523833403))) (node (node (lf 12147990681) (lf 1116994971498381370) (lf 12147990681) (lf 12147990681)) (node (lf 434227) (lf 9297942725255005323292) (lf 434227) (lf 434227)) (node (lf 8389402709) (lf 5903597689503081414664) (lf 8389402709) (lf 8389402709)) (node (lf 141304359002353) (lf 130855172161606) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12684861595) (lf 94568469331996) (lf 12684861595) (lf 12684861595)) (node (lf 1126004372998078618) (lf 1117002670025932840) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 909419) (lf 1062937482385784864) (lf 909419) (lf 909419)) (lf 3375413)) (node (node (lf 99517413499043) (lf 126455917625396) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 9298194943326812946490) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248952557) (lf 7305703364793423233038) (lf 17248952557) (lf 17248952557)) (lf 3375473))) (node (node (node (lf 1188963496369373188) (lf 963856091493089308) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877965025420) (lf 7895990173451506008088) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449862223) (lf 98415820914702) (lf 7449862223) (lf 7449862223)) (node (lf 8389500989) (lf 7231970443788607258660) (lf 8389500989) (lf 8389500989))) (node (node (lf 5838725143) (lf 126457260564582) (lf 5838725143) (lf 5838725143)) (node (lf 16443220149) (lf 1080973872201596956) (lf 16443220149) (lf 16443220149)) (node (lf 1843297) (lf 6936696422425988169736) (lf 1843297) (lf 1843297)) (lf 141303419248833)) (node (node (lf 88521357582479) (lf 13423067166) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311917) (lf 9150666016837537234984) (lf 68723839311917) (lf 68723839311917)) (node (lf 13429788191944845590572) (lf 1071953477733564464) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522881)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 1080980472224153684) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023635) (lf 6936696432321592819738) (lf 2023635) (lf 2023635)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 136353804124246) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1859779) (lf 9371954913417183887446) (lf 1859779) (lf 1859779)) (node (lf 16712114405) (lf 108861986488346) (lf 16712114405) (lf 16712114405))) (node (node (lf 85771370446980) (lf 1144001176099864606) (lf 85771370446980) (lf 85771370446980)) (node (lf 8781505959783715618958) (lf 8855148809891132719132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416773) (lf 16577495108) (lf 16443416773) (lf 16443416773)) (node (lf 141304358887615) (lf 8707755012281399296048) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 828750302635278472) (lf 1135032463510175844) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515577) (lf 9298275991627431346204) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 891787499318853640) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 106113677910173) (lf 138549740404776) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905906333) (lf 9371900847131911159852) (lf 139100905906333) (lf 139100905906333)) (node (lf 69826572574767) (lf 140746884644958) (lf 69826572574767) (lf 69826572574767)) (lf 3178845))) (node (node (node (lf 9463472261) (lf 15302418532) (lf 9463472261) (lf 9463472261)) (node (lf 1342104577880981538) (lf 6420169582758764707864) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12027736546106338197510) (lf 9372081032898448162936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023639) (lf 7231916398394055458848) (lf 2023639) (lf 2023639))) (node (node (lf 1812127763) (lf 1135001673426501676) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 900814493943431196) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967253) (lf 693631317556019208) (lf 8120967253) (lf 8120967253)) (node (lf 70927023611969) (lf 140750105870396) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8043618172539944263818) (lf 105563317338136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622825) (lf 9297942731852075089960) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 891797398010511386) (lf 1892455) (lf 1892455)) (lf 3424553)) (node (node (lf 15235063971) (lf 102266258800686) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 9298167918430513791028) (lf 12953575611) (lf 12953575611)) (node (lf 70926084202545) (lf 7305631307199385174030) (lf 70926084202545) (lf 70926084202545)) (lf 3457383))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 8855193843688383250456) (lf 97318390243469) (lf 97318390243469)) (node (lf 876611) (lf 135802840514628) (lf 876611) (lf 876611)) (node (lf 16980598971) (lf 8781541979780278698016) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295670937) (lf 1026927930309902400) (lf 14295670937) (lf 14295670937)) (node (lf 1466531) (lf 7084387479601361141788) (lf 1466531) (lf 1466531)) (node (lf 1567320846489043028) (lf 639585920185647112) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 141304358969537) (lf 17180917854) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 103914654638221) (lf 116558702215196) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 8265096200508301541416) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726115) (lf 882795696313892900) (lf 15906726115) (lf 15906726115)) (lf 3522869)) (node (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862469153) (lf 9372080998813587701818) (lf 70922862469153) (lf 70922862469153)) (node (lf 1153054011731837104) (lf 7231970431693979353102) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3359091))) (node (node (node (lf 1188972293469052932) (lf 1026927927893983260) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3288719375) (lf 8486367048604578218008) (lf 3288719375) (lf 3288719375)) (node (lf 16107962568) (lf 882803943590625306) (lf 16107962568) (lf 16107962568)) (node (lf 139105067180221) (lf 8707745998485074772004) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429659287) (lf 139651400097918) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 9298113862040845713436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838175) (lf 6493992579054663139336) (lf 8657838175) (lf 8657838175)) (lf 9482770506746634698944)) (node (node (lf 7010483411371519295630) (lf 131951999451166) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 6862999537914772619308) (lf 68723570810909) (lf 68723570810909)) (node (lf 132507057873069) (lf 12617613372) (lf 132507057873069) (lf 132507057873069)) (lf 3227973)) (node (node (lf 11342766243) (lf 138551351017536) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 1117015866312949856) (lf 141300197728433) (lf 141300197728433)) (node (lf 2056371) (lf 8707583863400931000346) (lf 2056371) (lf 2056371)) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 17047289982) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 9150593983432754987092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2007157) (lf 7231916395095520575514) (lf 2007157) (lf 2007157))) (node (node (lf 110512261243017) (lf 1134992877333479452) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 1117002668952191000) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1153057305031344160) (lf 5839167571) (lf 5839167571)) (node (lf 1153060609606975724) (lf 129753378816036) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642887) (lf 1135023667417153620) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 9150593952646429409308) (lf 2023609) (lf 2023609)) (node (lf 8657838113) (lf 792708307516522504) (lf 8657838113) (lf 8657838113)) (lf 3547567)) (node (node (lf 855771350710796430) (lf 95668786282536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399599773) (lf 7822257251347178405932) (lf 103916399599773) (lf 103916399599773)) (node (lf 132507057823917) (lf 1062957273595084868) (lf 132507057823917) (lf 132507057823917)) (lf 3211591))) (node (node (node (lf 1204363) (lf 12483387450) (lf 1204363) (lf 1204363)) (node (lf 101716705222821) (lf 139653010145376) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940565910645915652) (lf 9298240000213807661152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980549813) (lf 129752707727386) (lf 16980549813) (lf 16980549813))) (node (node (lf 1216014782356905990) (lf 1080956278874701864) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35737416622121) (lf 7822176177757792567324) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 1062958370958917683) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708850118846) (lf 129754184122416) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10404369013426501156891) (lf 1135039060579942512) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362543129) (lf 7084387480700872769566) (lf 4362543129) (lf 4362543129)) (node (lf 125909316706469) (lf 1071931485487611912) (lf 125909316706469) (lf 125909316706469)) (lf 3277083)) (node (node (lf 106113677893785) (lf 105564659515436) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298010295745849426076) (lf 7084387489496965791790) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132507192058031) (lf 1153051256375214188) (lf 132507192058031) (lf 132507192058031)) (lf 3342685))) (node (node (node (lf 11074117765) (lf 16644595832) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 9371648634557661675544) (lf 3288703013) (lf 3288703013)) (node (lf 963880284776317062) (lf 135800021942298) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153058410315284664) (lf 7305757417884556427296) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537345171) (lf 1008913530995081268) (lf 10537345171) (lf 10537345171)) (node (lf 132503030833321) (lf 8855211860285916020764) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794139) (lf 891789701160681480) (lf 1794139) (lf 1794139)) (node (lf 70926889525313) (lf 1071964470836445252) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 2214830107) (lf 126454038577176) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665754) (lf 900825489865179176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108016365720846502) (lf 1153006176398475290) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260715)) (node (node (lf 55528894308389) (lf 136351119769646) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 954873084648259642) (lf 12819325087) (lf 12819325087)) (node (lf 1657395039200722992) (lf 6493992582353198022670) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 774704907143184412) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 8855211858086892765208) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925339) (lf 2023564) (lf 1925339) (lf 1925339)) (node (lf 16846119099) (lf 130852622024736) (lf 16846119099) (lf 16846119099))) (node (node (lf 954862087519273106) (lf 1135012668542779456) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11363716797751741530148) (lf 8855274910680699322396) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701911) (lf 6936669400828223897608) (lf 69825498701911) (lf 69825498701911)) (lf 141304224751809)) (node (node (lf 52229017165851) (lf 136349911810076) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 9371900844932887904296) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941613) (lf 1153011673956614180) (lf 1941613) (lf 1941613)) (lf 3391803)) (node (node (lf 125906229436549) (lf 125356808634426) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228420168508112928) (lf 9150620994035402981440) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 2023669) (lf 8781532962685419290638) (lf 2023669) (lf 2023669)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 10470121500) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 126458065109076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 9150666041026793046100) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121131061) (lf 7231970438291049119770) (lf 8121131061) (lf 8121131061))) (node (node (lf 7379454317793297612932) (lf 837756401438113822) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 12013928496) (lf 14698602707) (lf 14698602707)) (node (lf 1139548161054703804) (lf 846773493277622320) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780631) (lf 1026943873429831776) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 9298185919634883772444) (lf 1564839) (lf 1564839)) (node (lf 15504023779) (lf 7231970428395444469768) (lf 15504023779) (lf 15504023779)) (lf 3227913)) (node (node (lf 35736342732825) (lf 13423149096) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472885) (lf 963880282963492908) (lf 139101174472885) (lf 139101174472885)) (node (lf 1080994218402152620) (lf 13288702022) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162443))) (node (node (node (lf 1597587) (lf 1638595) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 136355548954736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 954873085387358340) (lf 9150621013826612281444) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 991351) (lf 6493992592248802672672) (lf 991351) (lf 991351))) (node (node (lf 96217938911367) (lf 878300894926897196) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695672361) (lf 8855193845887406506012) (lf 62125695672361) (lf 62125695672361)) (node (lf 135254360244374) (lf 16577822828) (lf 135254360244374) (lf 135254360244374)) (node (lf 70927023841393) (lf 107764756545596) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 120407194837147) (lf 1144050654123114616) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622761) (lf 9298113863140357341214) (lf 12416622761) (lf 12416622761)) (node (lf 134705543946405) (lf 792711609138413582) (lf 134705543946405) (lf 134705543946405)) (lf 3211553)) (node (node (lf 864779649745649816) (lf 123156845821996) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 9298276001523035996206) (lf 4362592303) (lf 4362592303)) (node (lf 1144046262788374758) (lf 7231817309306648477710) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3277151))) (node (node (node (lf 13221798021) (lf 17046790270) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 8855148807692109463576) (lf 7315234853) (lf 7315234853)) (node (lf 110514274869385) (lf 135800693030948) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056315) (lf 882793494203629600) (lf 2056315) (lf 2056315))) (node (node (lf 14295474323) (lf 864793392365174842) (lf 14295474323) (lf 14295474323)) (node (lf 1080969475564880044) (lf 6862972507520915324956) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569883) (lf 1071933686255829000) (lf 14698569883) (lf 14698569883)) (node (lf 70926620958785) (lf 13288325190) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88521223397517) (lf 139648178307096) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004373065261234) (lf 9150449844055423057960) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1925227) (lf 891800696545394720) (lf 1925227) (lf 1925227)) (lf 3211569)) (node (node (lf 95119098552483) (lf 13423247412) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 9150539925943575281722) (lf 17114325151) (lf 17114325151)) (node (lf 17248952559) (lf 8781388847497343172622) (lf 17248952559) (lf 17248952559)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 109961632899100) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846773498580074636) (lf 6862972505321892069400) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 140754065391744) (lf 6375989319) (lf 6375989319)) (node (lf 8658067565) (lf 7231916400593078714404) (lf 8658067565) (lf 8658067565))) (node (node (lf 1237015) (lf 116561655914580) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 8855301932278463594524) (lf 134702591025317) (lf 134702591025317)) (node (lf 105785658228184424664186958) (lf 8781343808202534502408) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141303956250849)) (node (node (lf 52228882915343) (lf 94568603549726) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 9150593959243499175976) (lf 35738221977629) (lf 35738221977629)) (node (lf 13429788193594314408036) (lf 96766419255344) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425)) (node (node (lf 8412526037914533249156) (lf 13423345728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 9372062987713613070400) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007219) (lf 130851414065166) (lf 2007219) (lf 2007219)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 11274838056) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 139652204838996) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 9372062998708729348180) (lf 1614019) (lf 1614019)) (node (lf 7852564533) (lf 8707745992987516633114) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171595) (lf 1080971123556745246) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410598) (lf 7895918118056491204636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 12617932860) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186634747966) (lf 8707746005082144538672) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12416458905) (lf 1144037463741677664) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 9150666010240467468316) (lf 2023591) (lf 2023591)) (node (lf 15504007331) (lf 882780300064096264) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 10625756967207516225560) (lf 125355600674856) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103915996946589) (lf 8486457131592242069548) (lf 103915996946589) (lf 103915996946589)) (node (lf 1957999) (lf 1146974) (lf 1957999) (lf 1957999)) (lf 3293515))) (node (node (node (lf 2483101701) (lf 15033524320) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173576) (lf 139654620758136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 2040055) (lf 738678306127511584) (lf 2040055) (lf 2040055))) (node (node (lf 95668115988618) (lf 1026927928967725100) (lf 95668115988618) (lf 95668115988618)) (node (lf 11216124826914795126824) (lf 6641602571436743295004) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967255) (lf 17181892736) (lf 8120967255) (lf 8120967255)) (node (lf 70927023808609) (lf 12617236540) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 120409073901723) (lf 85772107743256) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 6420241649148895789096) (lf 12953526425) (lf 12953526425)) (node (lf 1099004218327990436) (lf 792718206208180250) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227941)) (node (node (lf 1335331) (lf 138550008840236) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 9297996781644673400884) (lf 4228341791) (lf 4228341791)) (node (lf 1144045712696983726) (lf 6493974567954688507918) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3359079))) (node (node (node (lf 2617319431) (lf 109964250251288) (lf 2617319431) (lf 2617319431)) (node (lf 59927477755949) (lf 7822176175558769311768) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 103366106644540) (lf 745551) (lf 745551)) (node (lf 17114833147) (lf 9445615759235775758368) (lf 17114833147) (lf 17114833147))) (node (node (lf 14295474329) (lf 1135009370007896122) (lf 14295474329) (lf 14295474329)) (node (lf 483379) (lf 6862999529118679597084) (lf 483379) (lf 483379)) (node (lf 6510256157) (lf 6051171642093026263048) (lf 6510256157) (lf 6510256157)) (node (lf 141304359002337) (lf 140750776959046) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 103914386186381) (lf 95667980976156) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 1135017068535447592) (lf 1548349) (lf 1548349)) (node (lf 876643) (lf 1071944681640542240) (lf 876643) (lf 876643)) (lf 3391797)) (node (node (lf 125905692565667) (lf 131953475846196) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 9298239979323086733370) (lf 70922862567473) (lf 70922862567473)) (node (lf 141303419347121) (lf 792711606051405838) (lf 141303419347121) (lf 141303419347121)) (lf 3441009))) (node (node (node (lf 1188972292462395396) (lf 963877533110681628) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877763625100) (lf 9150368770466037219352) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989263) (lf 12013649934) (lf 6375989263) (lf 6375989263)) (node (lf 114852675792889672658419772) (lf 103365099356196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893331) (lf 131954818703472) (lf 10268893331) (lf 10268893331)) (node (lf 16443154597) (lf 1135017067730141212) (lf 16443154597) (lf 16443154597)) (node (lf 794719) (lf 720650713478463496) (lf 794719) (lf 794719)) (lf 9482770506747171700960)) (node (node (lf 105014166282383) (lf 116558836432926) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311901) (lf 9298239969427482083368) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429788193594314358828) (lf 1153018271026380848) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3547567)) (node (node (lf 3154452519) (lf 126456722931776) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 1008923977697722454) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023603) (lf 7231844337501482516506) (lf 2023603) (lf 2023603)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 11678081070) (lf 1138823) (lf 1138823)) (node (lf 10920724719606218129416) (lf 138552827412566) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1613893) (lf 9372026971011221946454) (lf 1613893) (lf 1613893)) (node (lf 16712114389) (lf 8707755000186771390490) (lf 16712114389) (lf 16712114389))) (node (node (lf 94567463469188) (lf 774711504212951080) (lf 94567463469188) (lf 94567463469188)) (node (lf 1071961176664227982) (lf 9371657643955939688476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154714497220) (lf 1062957271447273523) (lf 134154714497220) (lf 134154714497220)) (node (lf 140204578824383) (lf 8781541988576371720240) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1269787) (lf 1080990367493259366) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 9372062967922403770396) (lf 4362543157) (lf 4362543157)) (node (lf 59930162274341) (lf 8707754990291166740488) (lf 59930162274341) (lf 59930162274341)) (lf 3293455)) (node (node (lf 123705863954589) (lf 139649252048936) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084401006900703232156) (lf 9150548925446248644652) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 110621361578709332567638062) (lf 15838838892) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3195229))) (node (node (node (lf 1122437) (lf 15436636262) (lf 1122437) (lf 1122437)) (node (lf 1342130966160048162) (lf 7084252369413516525592) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 127008023060679) (lf 12013600776) (lf 127008023060679) (lf 127008023060679)) (node (lf 2039929) (lf 792721501656055840) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 1144008872681259052) (lf 1237139) (lf 1237139)) (node (lf 132503030849709) (lf 7822194192156302082076) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510256153) (lf 738667313829806088) (lf 6510256153) (lf 6510256153)) (node (lf 70926889590897) (lf 8781541999571487998020) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8043618171440365453450) (lf 13423018008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 9371729708147047514152) (lf 16711622809) (lf 16711622809)) (node (lf 13208400242012121219110) (lf 84671791349786) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457321)) (node (node (lf 15235080355) (lf 105564793733166) (lf 15235080355) (lf 15235080355)) (node (lf 12953575599) (lf 8855464075059188760628) (lf 12953575599) (lf 12953575599)) (node (lf 70926084186161) (lf 720654012013346830) (lf 70926084186161) (lf 70926084186161)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 1080971123154092056) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 900814493674995736) (lf 130304007577765) (lf 130304007577765)) (node (lf 876635) (lf 135802974732358) (lf 876635) (lf 876635)) (node (lf 17114816747) (lf 10738188320) (lf 17114816747) (lf 17114816747))) (node (node (lf 12147990661) (lf 1080969473014235200) (lf 12147990661) (lf 12147990661)) (node (lf 1466515) (lf 900822190524940316) (lf 1466515) (lf 1466515)) (node (lf 1567305452923551772) (lf 78074452492296) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 141304358904001) (lf 1071986461069115486) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12684861581) (lf 117658213859356) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311931) (lf 8486457129393218813992) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846266603) (lf 891802895568650276) (lf 16846266603) (lf 16846266603)) (lf 3359031)) (node (node (lf 125906229469349) (lf 105565599039546) (lf 125906229469349) (lf 125906229469349)) (node (lf 96716463925156082222497824) (lf 8855446067257749012544) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1007733) (lf 103363622961166) (lf 1007733) (lf 1007733)) (lf 3391859))) (node (node (node (lf 92919001325703) (lf 1080949681804935196) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449485359) (lf 8855301930079440338968) (lf 7449485359) (lf 7449485359)) (node (lf 1835208) (lf 135800021565466) (lf 1835208) (lf 1835208)) (node (lf 141304224719085) (lf 108862657576996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671546515) (lf 963886881576763476) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 8265105201110486532124) (lf 1515699) (lf 1515699)) (node (lf 6510338081) (lf 738665111987978248) (lf 6510338081) (lf 6510338081)) (lf 9482770504547611443392)) (node (node (lf 720663361889681550) (lf 136350046027806) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570745373) (lf 7084360466799689891884) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104127639781) (lf 1071960074803331132) (lf 139104127639781) (lf 139104127639781)) (lf 3260741)) (node (node (lf 11745435815) (lf 139650862661696) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 1135039060915486832) (lf 141300197728417) (lf 141300197728417)) (node (lf 1859795) (lf 9445453626350655242266) (lf 1859795) (lf 1859795)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p26198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x202c0a180951f0635247bb82f101de0f1c1d2827307960a0c2e48fad103d0a0e40588b1028602547c18d491eee0bd414148b58d721b0c49940ef9162202c0a180951f0635247bb82f501de0a0a42ac6490c97237c471892b0d8e2482077c8b11016050c04a8f831a923ddc17880ef074a09cc04b8099030e175418c82f50c96142438043279016192c37c40ef812e02640c38315052a02547c18d491162202c0a18f7705e211ac3ae838501de16cc2c88f5d117e22ec455859d1ae903be4058143116202547c18d491eee0bd407782839aee3e446e840ef9016050c45880951f0635247bb8099070a025c0c3810f062a0a5407782f10d56314c6288d2f050617547ae4283916a2154455832705062d2a7bbc099002e009c04b83a301c60f1c08781869e7718dc3254e8f814e01d438bc7170fde1c2a702c099012e0c1418081869ba33e1c4224d699122226c36188988f331e6423048b19f7202540a48d6890930f0c204480b9f66212440581ab035a06947db8813101e026404a88b1104e048469b48b1802e009c6e8480b9092202c6bb883711621ac43628339109e21043ae83c31eee209c204881f1f760e4411d881a9ba30e04071470f8fc21c3a458c8450d8220da445c6371e7521ae14c888a8c9b18dc3264823904621ac1b4886690470dac1bf88b090173ecc1ff8f6f08d6025442488271f6e3ef40ce88131ba20d941b48823103609bc13a81e50b1a1bc4422880b1f71374640983ff0132025c7028dd102de3a3a7dec83710923eee26c880e90170ffc7db88371ede209c090880f034e202a7dcc0991c153ede7b78827013206ac0d2880f10260dac0908e049f6b0a5410585ae9f673e0c04b8db7013237cc7d9816f1c7d3ece04b809902fe204a492c9250ffd3ec638c87c18fe21f027d6c0971f593ebe3b882e49e2b0cfc78a4fad9bb20a147544fa387861b7c2074f839f063e8c409434785ae04841a34fab85ae0d1a7d4c305060205f27c1c1891f051f9e7d386ab0eba1b6c447889906be18bc194860907c21dcc3f487e70c813e9e1d683b3111e1d7444e4fa590021ffa7d1c099012e3e8c70481651bad3e8e04c809702ce05ac6d546478c6e0cf43234fa1899a05bc0924f9f8622103a7cec1ab08191dee3f8877a9017130c4054f9b891212b26bbc0951aed3dde04b8f769f331fa43ac476590021d927cbc2030a913e4e1df8f929f2b060c1724f9383fe0b0414a4f918c6e191a7c7c6371e293e3631b833d1e293e2e2fd868a9f130f342d84f81866a0f0c16584088ebb0f247c047078e0e1d72172c2d505c9249640087e291bf249436186bf11bd249649286cd11cd3e1e42486c310553e167ba821c8e7f1f6c39f4f838132025c0bf4f8181320b6c33183549eff16243464f7d8ee63dee3f487e69ef3188c3454f778b520a627b7c09905b63dba7bac73f0fb61faa0c1c7570fc905fe0bf831103053dce3f8872e9bf339241a28df89ee3189c3454f6f877a0d323dec7db0f793db631b861d1ed60c0c32347dd8c6e188419986468e131c243ee85e49ed7143c2a447718ee21d5e3fb87569ed3198c352475f8e121d7c17e473d8fd21cf23dbc8010f6d3d9e10585a70a951f663ed87d89ecb17f418d43df8ede0f7a7b1c2db0c72198c3024f6185b20be27aec0951eba3d7e1278d72925f24ac49786b311c53d7604a8d5a8537195c351429985320c3c14d4f5b8376083a348c2db069e17c418d468d8d2217a43464f5985b619741a94f578c7a03f424484aa9eab18dc30e8a8c9ea7188c3478f518bf214ca798c2db06993c1e31b8f50969f18943474b4b875e0f9417e8f070edd2d2631b8f308a7718ec10385170a8d14d65a78b4b09662d22208c5350bd614ea206c411060210327a8c33d0c3e192a7a7c301061e08d261ccbe9186e1acc61c4f4d8c5214c27a5c6e107861a927a4c33b046d3d1e0238f2882b305647a14f4581ae3d0e04a804501393d0619b81a102393cfe20183f10635027e04a826b008e027a3e1c7c30efb1f843be4f3d861e102279dc3390c993ce60248430889310642244f358c6e3cd279bc0950092027a79ac33d0c9929e61da83bb14f12a4e19a833b03652a462f485fb093d08e612e809e846708cc1818238951b0cf43254a8b95162a3454884b115253cce19f864c9e630cfc3254a8f951e2db45b784b116c52a3e5478b6909662d72547c4b7097a2d6a545ca89151e12cc5454a89896e12f45444f2f812e02d2796c61d0c893cae04b80b3016a0234045810507960cec7794f29812a027a3a0c7ef0e813c9e3e787a28e93104c28f803b08491c1638287489e4b156c2364f238bb2120a790c03b082610940e68f1f8f021ce63d887389e3b172c2ad858e8e871fc43a14f1b850202a278cc0a91deb3bd43a14f178aaa09fc11f4f158c361922789c08d01163c4619d82309e1f1fdc3ef47858fde1e12786c5bb0ae13c2e2a985709e130bf43aa8f0790021d7a782c22901193c0e02d80a89e03172c2404eff879e034e32b80d29dfb02a422c823e9df71fbc38b4ef982260c6a77bc7ef0e453bd63f887188e6f1f8439b40d38c721b5c35240c7818e034c0194ef38c76080c18d41e183a607840194ef18c7216b4777c20b0a993bb610185469dd7080c21f85489dd303f42554ee780d6112a772c31f06b20f82771c50d0a7d) (q (ReplayFast.packedGroup 6 0x3fee0a68fe49ff30a1411f4ff785160d3a7fac49908453fce0dd80329fe3132c0934809893618123b5c76b10113fbe22f84e09f9f05347e74fed8a4e14bc30241138226226a7f4cef709963fa40924feb89921e427f4c00f0e053f9e0208fe680eb014c03a4fe7845202227f2c0c102753f0e1f78fc29fc70a3c7974fe1894a1fda7efc5530e053f76008823e9fb7014c0534fd99f8602227ebc10f022e0c6a7eac051014d3f4e0298fd1850a02a27e7c0c101c93f3613e80aa9f97154c13e82409f43198c1e4834e9e570a047814ee582de3e84771c007014d2a2601680e291370894116831a8fef016c21d47f580d202ca3f8c27d1e051fbe02987e184fa02a23efc05d1e551d6631987588fb7091c7af4239812a08e23e7c4c315111a663198ee28a7f18cc29f44238826108a213c413084d10862098420884b104c21246418c5e1902318c6310d311a5e31886968873105421c443d882a10f2170c2d505c10b8e16a82e285cf0b54173443b882a10ea3bbc3ad1dc91db616d889a8ed71ddc3b5474b8eda1d2a395c76d0e551c863b687208f231fc43c847b58fb61ed23d4c7f70fbd1e6e3fb87f48ecf1fdc3b347978f9e1e6a3c4c7e10f111c0e3f787028f2b1fbc3d444618f2a11823c9c79308c11e463c884608f1f1e5c23047038f1e1182009c7030025053e0a7809c9e0711cc7814f97808610c278ac6371e293e06378888a864f0eec1934f6b8c763e5a1f3c49107cd0a6e31c829a9ecf18ec7b34f4b8c763daa36fc6df1f013cce31c8f4a9e5b18dc7994eef8c6e3cb2546c637151904f604c813c8273026409c413f813204fa0a0c0990281112e20c844a888b106422240b9812e02e2773c4191dcd1a8631c86a086ab0b6c1aa435385b60d4a354c6390d511a8e31c86a28277026409d449588361252050c0950141026e04a809a8c8b18dc32246a78c721a9a2a4c63b0a913bb631d8eee8a9b18ec2a645458c761512775c63b1dd9151e31d85468a9718ec2a544478832111a28dc41d0a3510ce20b84328863105c21841c185ba0702774c63d1dd502de04b80b68167025c059409d812a02723ffc63d1dd112a631e84a8895718f425544af8c7a12ba2fbc5f70ffd3f263718f8c9e73105c79c47cd8f9a1ebe3e787ae816304547c3822d044a1d7405881ae9f8f1294230843b0f221fc43c347d1850e0c6a3d8c7b10fa13f1634a859e81631d7404b83ef05820c6c03280b09f8710047de4fc1809607b27dec05f1f793efe1f7828d05a13ef6030831a8e2b1f0c2b840938eda1c52048c091002a024a787c6230d111d8633a84e08bcb0434281819885fb01647b441f385fa1794787876083d707cc00d81ea816b025c033829101693eee24584d29f7305e418d4d2f8e0a1ca23b1c2fd0eee1d8a44ec6fd113a1bfa392c7f10e491cce69787329ee70cd4203479f9ee61e7a6a5c27503e510be20b842e9a73352c0a38d389f6f0f744f74fb383ba08ca7d6c417009e10c23d1c7a30f9e1dfa7d3c1491a7d3e6e330834c96f719d42b94b7996f22dc435b8b7a9f0f017401f80889eef1a7414985b29ed3043403a4f5d8296052469a4f4193fe27d435b89fa8a0b1414270435185b60d423f4c3d505711eee3f487ba8ea71db43a94d75802a35d23efc7df0bc935a66b481289ba301140a980c101d535de01181ec9aeb008c0f44d69801a090a697c7cf0e2110d620b843498a7140c26f4c51821a01ea5a5c16709fe04340c9407d804a11b203dc07d000201ea577c311080d24ae20b892a925f03e47a0492b809a10d2490c1ff052d23ae3bd872e869f0b6c1a748e794863d0457747238e461fbc39648e380ba3cba39ac76d0e69237e467846c91ab18f47cd48cf8ac6158430248bf87aa065245ac1ef05da0c6a458c5eb0bf21a3a44ec61b0d1d226e32e834e913310743024895866e101a449c5090505224608a808a911f1f3c399488d8fe21e7a256c63d095922262f7868e90d718943444801812a200242ac14b09c1207e04b880180ba02ca3ffc30b0c02151a393c7cf0e4d1f9e021808e8cf719ec34086048f8f1a943d2477585be0b7401947518f621d423aec17502ee0c6a3acc1f91dc51a963d887c68c930cec08e43e7820212aa1c2c63907923da21a6c6390d490be616d838505f20d3402581d5018200ca1f1c33d046d0c9e32886310d5e167434b42838b9e120a077cf83012a005c0138143116203bc17580e3022e3522077c8b106ae202c7c1809701de0a0c35583e7064e224444d8fa711320f8c3b788010ffe192437787e7112a227431886510d2e165c2ce886a8c9303bc193889b09b2224a193c3271f710f9e0778fb9101619241f38327112119260778fb9064e226a1f3c2830d5622c41ab8f8306520f9c3ba87770ffa1dcc3f4875901de3ee430482e50c921d74193888d113a0bc41c28651111219dc2b38f5c864f025404b83271a5d192614186ab01de3ee445883570286202c04a8097074a0e8c17882730ace19dc3298d2f111e0c9e0b78d6e850703bc7dc880b1aee0a0c6b48121064e1d7446788d70d862352193c92f116a239c35688ea850722c40a18017004e18dc32482f50c3e03aa077c8b10286202c7c180951a923ddc17a80ef06260a0c19388551aed0c9e14188b11016050c04a8f831a923ddc07783cf06260bd419342839162) (ReplayFast.packedGroup 6 0xc44180811c92bf259c4ae84b312bd423600a908ca2d3259c25e8960a2cf00b40f750dd807e4374044515586b627323fbc4730fed41ae2f785e720d52fc60b78fda970b12945f84b7f8c4a1a1a06dc3cf0d4d032e06d80cb00652aee25587ce956f06ec23184690082018401943799fda0dce027843486df0dcc1bc836717650d8e1b7835d156e0d6455d435d86de0d741b18b7e96fb097c88c436f95722df41b78b84971b45546b64b83a2ce2e345c183591711459e8b38b8506ca2dfa8b3c35f06e22df207bc0fb01ee00ca8b2c5a708913b9677b8efb08ee3b928b1c05300b6331a8b0c10100652ff62a0844a97f326bc4d684b713692fde07f8032950f358c28f8d9e950b014c0524a8395062fdc54284b7150d2fde25d84b917f92a0e5fb8a8309862fe28afc2ff1e75457602d8473015929ae5358a670ad229922e4c4670b921632860c60f2181456e7bd87d6a2b31d943f9515788ce306e31d86390b5d301e0298076980701ac2244c018096038a545c0bf01c51f3e54587cf180212e425a8c069803300c25f8c1a8f9f13043e784bb180143a602580e701ca0b648745155894a35ba8a9c5cf08f945467718124a29f0f2c14b514d820603e40454f11811602340ff8f10a2973c9c2725149807a42d28a3c33b046945161fd82cea2871e8c271514188a211fa89fc499227b108c3d184dea27705c4059513982e2207a89bc119226b0bac07151338aa6090a898c5531d0d44be3ee81e8a25b169c895c20b0a8d3cce32b8f32a25300cc3ba82050635449e32c865b08d90eee1dd8696a24b005401181f0a2470a4c890c177016d090613f8240a23f19547d5511d80d23cba88dc6510d2d1b5636a83cd0b520a6a88cc55b0b21445e32b834ca22b05bc26690eb014d444e2e685b0a2230f3c354510f8a9e19ac2c8510d892a419a2b9c7030f7e15ca11cc0470471442e2ad858ca2131cfc3ad50bba1763f92883c4670b1d44160328f3ea207127440451018996137a87fc46121fb3c9c26e50658b2a163c32c9064a1f7406c26490aca1f317fc2b250f784f602da87ac40505a5072e0dc81caa1e7132c3c850f19df61d3246fc41911bd43be01c8ff4a1db156c2d950eb8e421e62867c62b219d43a605f831aa1cf428c15d80f91f0d43960048076a0b3416427847ed84fe1fb2871c037201d438625284f08fdb154c3cc872b0e961fb278fcf1f0395437e01c849918a61e8c211505588e2415286ec02101d1430e28786048fdb430c09247638ec61fb2213c03b0a3e109a86dc05b08e6029a86cc7890f25435e3ce8c52a1ab314c3ce87a11dee1df409280030845434e27f816b08ee016c25284f10f664346390907ca19f07947b05087821a421a866c5530f21432e27884a1088d432614080aa847f154c125823ea18f09f4862c553047d40ce81984228fbf018c22487df088d430e006823e9e3711e478d50338f4640ca860c3230c8142fe18a8296a17b1e543ce50bb878e04fa85ccf191ff142de3cd8676a16b099479450b38f2e1e2a858c519038142be26884cf0a4614a430250ad9e4e1182855c7210f4d3c0e7fc8ef51e0542a6258843aa14f05947ed508780a6421a629c49918a5429610385170381428e02e87d1113604647c350a1820a12ba786c5511e19427e266909d88ea1c0a3e8c0b30fa23cba7f3c05d1fcd1f461e587d089231244256503389f640ca84dc0c1027d403e17e805908de1294807509988da04fc332834ea12f0764019509586020602849c167099a04927dcc17b1f7142462658165024a1c8c0c95025899605948128124a11f04647de4feb9fd61c62846c02303dd422e77a80aaa1131064792508782d613fc83e90858326420e447871ca1031c2c77d907ca0ff01b418d507d88ee05ac053507b8a5a40da83cc331023901d60868074a0ef13e426e4efd84fa06e477e5075807a0272009c705002541ce1358047013541c613280a0a0df00fc045506d866a08c2316c0e30c5a0392835c75d103d41a61978f60a0cf157c832c55d0c09418e07180e50c5a3d82830c1151fcd10f621e827b0a7a16c282fc7890f414176252843a9ff315540dc8ff8a0b7009c07250598f221eaa82bc41708d941562aa8790a0a717fc2555051842201da827c04d086101ce800871700e54136061849481db14b47d640e781da0064073457f8afe11b2825c4cf0c0941260b88ffa8edb0f143b650378ab6097c81b4fd39df63f4a823c4a51401411602e819b02ee05d444d80889fb3097c7ec504384ca3cda820c04f0a5a10d281fc6570d510f261e486630d5140f628785469fa711e47e9503b8166019418d5039891212aa81bc5cd0b1d400623c9000a06b3fa43ce4fd98082173411482cd1f7e0b4c1448ef91fb140ce26484de9df3046c77c501b8992406a818c4230f0a1de2817c4f1205b1ebc3c5502b8c4a1a2a814c0390efa3fd212ec04704ba026a813c0ff020600ca812c7270e3a029a811c0ad1dea08fa810c66f0b7e15da80fc021011540760dc823ea03713dc26f5019885e405e3148532a02b125c21a50138cde16fc2b9501184fa3f7438c80a89fbb1d0c2a9827d1fba1e42807c70b0f0a10ea806c27d1e323f2a805c0050845402600a80b2a00b401411f50079f7a0222802c74b0f31400e024809ca003014c78d4fff8d521be27fec4050365))) (q (q (ReplayFast.packedGroup 6 0x6643cf84e48ae715442dd8572a5270bc41d05291828e137a947d0ad0ec14a363ce8760a517099c8cf52898d4a15d2943c167099a13c23a7c7c10e9d4a1606081551801416626484fb20b14a0e28f82550ae1453e3fa914f22394a061e08406a4ff054c903527d829613ec3b0879f117d49ee02e806908a949e614580b707820b3a84bc1e7212d49de16c82dd03e149d6178815b07f60ea2939c4670b2149c603387d0a4df18ec31e806908952fde244849e82ef0a2c0bb80b88fbf04547c34085810a447414582870fea106402e8097007e46d47c387750232428c931863b0895021688e828b0fea482c02e822d0fbe021422484470bee041477947df845a447414582870fea1064905805d012e1dd43ef9263089618ec29d8bf6a13b13242aa909c824f13340b38126a4db0d541e28f2ea4d703040aa804b05e203aa825c4d1209549a62338592a4cf18ac7b052658bd217e429b503b8eba40ea931c63d020a0c6a930c3a1025a0ea292fc15b1fae06ba7e2c4751f892fde02e8097113602145fb51b582223e1a253c101094d3c7e01d8f1ea22b05348da509188ee4452812c1472049422e0a39090a01b092c8064fdd84963f7277ec2471df91e36142908a82530924094443b88de10ea1b7c4730f190d761b7835ca4bb00e47b441838646060a8d3c147234d47e635f91f8801f00440074fe188e63f8289bc03f226d3f2e1258fcaa36714648d95199807e46628cdc0412335477e1dc91de85cf183c173525b8c3e3cea88fc3b9223d1c5638a8424a3e70e3c8f95259809210ba92bc0fd11a90f9e31e83e6a4ab187432352538b964462928c5d90b21493e17881eaa49b1554121524b946e27fc3618a38a493018c2288f04a48f03e40c2524588a21202921c7bf0ae9490626484f0a47f114490b51b38cca1592253c0fd094e46ca7e1c2330681116e01f8891022a05340898fc308b53f3e01f81151f9d3e267c485aea47b143c775519f8096467a91dc049013548e62298f96a46f05441a481730271044e91b808b0226023291bc06100be3be444d8090a46b09b4794523389fe129423784f0a463018c2288891807e2242782c0411e0948be40f914f11c548b619f8f908ed33dec3b4522b8932406a914c0c90065489e029907ca44b1324270489988362262840c05321023da2911c61f0c89488621e870aa43f174c2404ff782e2134405b8ff7240d487634985aea437016482e5055a0aa1e1a90cc44d0901432e23b90caa42f17642404f1f9e3e1092909c215048e014c01b9212a42b1dec7fa40a782d611dc27d84c9014d484e03b8efd8e163bec38687431df9484624484a8a41f174c906c4530901482e02e8fe2a4130a644e04d2f80ba207c69788e2a3eb0e243b64183a3ea060c8605207818204e27f9c41900da3fca82ec46f20b93d7628484829c9337d40b78e488c2f185c1724d399eba34e2902c1fb0b361a62901c60b24030cac320476381e21d8a8ffc46b012e3ed414c51fd85e207c28fdc3c5052947e63048640a3ef184c17251f58c1e0b8a8f9c32d23e3189c7b051ef8dce0ce47c751ed8c3619128f5cfa5223518c63288630a3d30e8c8f3c3c506a947961e285b2a3c702641c48f58814b051c052508b88f2422c7fc40a988f202a28f0c3cd222d477e32a863096fb17345be51dd8c420ccc79d51db866618847b0443d88e610f28ecc5d70d0616428ebc77d0f25453620c841b095920de41c883700651b4e3698f8e9a5f0f2c045808d229a04640ff831a8f9b187c5a445a18b421f3427740a7814e13c23d9c7210f6504a62658345025234bc12051d59e6a3cb404451d387221032870c4c921c147460dc8f1680af01a4224405580aa015a8e7c15301352fc623b8bf0a1e31f8487882b6a383011c8e051cd82be3d0a8e5c1531e85472602382671e5143de26583450252003487b51c788ca16da8e2c0470139470e1ea814b0bc94706133809aa37f0cd420742418aaa09023d8c70f18a102a63d880a8a37b018c04651bb88ca00ca8dcc28f223946de08a8090a36b03047fd84cf236718b424f80e49aef00546bb47b18e3e1ec42cf51b1804614ec22447d38e961f4a8d7c45100c611228d6c47b144546ae2878544814f1ecc39080a6a353011479451a78996059409351a5807a3ca27e8c70b08bb3bec7e8445b82e606ba007c45b001e117409483450e52468e382824282530d140a48128814b05940ca872f0e5a1c9477d80ab014a115c0038124a343052c45f519f85e207a28cec15b07fe0ea28cdc223037607a28ccc0bf022203a28cbc22905a5465629585250c09464e0cf87f485cf0c8c173443d80b63bec3c2843d015146461798604a31f154c128834508c21e3c39387050252003489950d184da02823c6cfe100b643443c6443b80b21294817843aa31b132c0a381248ec3052c27d84c90ec143de77b8741024e08f40b190f6a19713243ca8efb09f641f40b580512195462e10a80768f47108c3d184dca313043449f456f8f021a942b751878912461608284aaa30705c43fa5181889a10ba8bfc0c5092924ee086893aa2fb1df4210517b8d0616521fac3f5044e0b4a83fc06b20fd45e6024843480af015c3af5177805a006c0745175807201d28b9c34f027d45c620c846c83e714340f9516f80d2111a8b6c337081512b607e84aca2d7) (ReplayFast.packedGroup 6 0x4936136809aa417039419880eaa36b03041a592a8989f052c627513984b64a4a87cc4ab21cf17ec87c50d98a2a151a851c0c102c12a26544919ea0d70cdc08e475d808a1d7282acf3f05a53b3612890c49d8f1c1486247af88e2129490d86950f171e2c3d784ee9d7f09948d44ca181824aa2282c4cb028e141264ec4150992326e86c921a9913105490d84c920a909861308157014131ae1958218989f19d42724175899210ea042cc4f010902c6000905c810b02c404285f30bce114c91c92170a6502c60428175193902160ba805d2416025c6358085208a3282042c0b118d605d49058fe7010a3afa058cfe7016131f60a99002816310546358175241600fc0588ec71caa11bc6c491490eba3b3475884c90aa64a3a635c17500ba025c635904518fa326c20c8775007a316a63ec175012e01748228c89082a11c401f88e304f615540dc8c5b013a3ca40a98245257231f2822c41700861dd2635cc6b20d505de801803f0116035c92c40b1807e021402e81770fbe02c444d822d208a4a82835cfe702ea36127f3c04308a634ba07ec0fd095d3e1e0dc924c82eb05d4627cfe70232044411c90a28ebb0984958417582ea313c6458c8d0eba31ae471881f234a0a2c8734c4fa5ee238a0bac75d11c6207c8d2828b02ea32b465790e6988f132489f475d8eba238c13d929d1ac51d760ba8d9e824b12940b39287099a05143d587ad0e4a1e249aa8124801b0944006417580ba45247c3817702ea41843ef8c4f189a08b4112903a82eb01747c381772292107c20981c311c6207c2ec8f2322720a1c0ba84f50fbe31ac11682bb0aaa41ac3ae8c4526de11d4266866b265d31166238c45063545ee02093389f0f452420f88e3103e1764791828b1f0e08a411690a3007e4524905817922f64db27c3d1491f0e46d408c90a380ba319463387d098d7238c145920b18da31ac85153718be607029b7c5910b2a157429b536da5a606040b0830520c703e4831517b8a160ff42eb917b0d063d549328ffea66b05c499a4f8b8bda3e2a21cc4a508714dae34a8a268baf098c2eb536981f206029b3c141027605441a753658bfe151a2ebc5d726753d962f88f64a6c717ac2b2536182b60bc41cf535f92ca256435d896aa6bb18a424f85ff0a6d4d6e113822106353b8e0b28ee323194d663c48744a6af018c2288446a6ab001c82e5353a252082418d534f86064d3a4f7c9a9059227ba9a8d17108a94d3e180829ea69b098c2ca868520c9307625284fd0d2a30728bdc26322f54d2e1de82d0a69311dc747534781824d160a680e2a6871e0c0498f68a1b705ac86d508f807e02348478090a6834ce416682d3077e3cfc8b6530f878616ca144c289261d4cfe0aa8fe4a67b058c0aa84c71fc94cee1fe82d2a6730b6416e81e8a37b11448de530f851a0c6a927c455090122d602592b50046019445a513385b24c3a091c04b05e2493c8cf802d037a3d34075400d868a44cc0068122a66f1a4c7a086b90d7a288a963c5e70be218e4963533582a206ba999c56508d94cc6269846ca60b427498252e9a5d243ba975c51f25d53fde824814d1fed4cbe24c90fea65b11dc3814c418bf61a1a61fcc41187e0c6a995c5f5093d3a3e0298e8ea65318e42da5327805a006c075532588be1372991c1ad09054c5e1fd9316a64318dc31c86fea49f096c927531f8bb63d7293ac25b24e94c768258140a637142424253198e361e247f0531784b60b4a974d2e90ef14c5610491288a0b19bc282528585e24a1297fd2ff09554a8695084a90bda1224956919902b63d82912c4fb24494b4e05f92d2a62710740de8032924b249434b531185d20d02987c32d06354c36034844926174474105914ea5fb4bf40a753098932450c877530795222d3a982c77921dd427e2a8909ea607030c24f5301801a40123e3c7c70aed4bfe24480e4a5fb005489d52fb81660084071832d035d4be617680e6a5ef09ec94e52f580763fd23e5c27f0aaa06e480247918f221f2a979d0cd0f554bc633a814909c10a6e36c829aa5df0f9c225475d98c631843ae52ed877e0a5a975c4250f8615d2974c7852435066633a8198a5ab12243ff80e28e47051496a8723253d424e3929092a5cf00b460052e58aa211c438150e580721d2428f8255042a1e0c78f809321c94b8e0a384cb21bd4b8637a840c8ae7095c33a8572a5bf052487b514ba2961dfa96ec46d25b719941a952d98a86112a96bc14525ab0d1409352d381820602968c77b21dd4b3e0de851aa59b08440f752cb87aa09fc12482b8a137054c84d47598f521ee43ac52c99afa49ac6a052c78d1e1be2962c4c92465072e0e58780a5470464951500ba00a1de480552c380063bdc8c650bf862242fa960c741047d4afe28f8f1ea57b17fc29852bb8a3e38e295cc4cb20094ade1b88182a56b0b6416e81eea5670b7c16c80e8a563057c04d52af85b20b742f786010a6207ba956c03f022202fc07252ab861e0602111c22b04460c6a954c155027d4a9e2529286a54b03e418d52a385da30023f4c2570fd14a8608880bf02114a7e0b39296a53b1d243c087052537154c127901ca1ab1264265814721a9463e2658149231d4a661e28296a52f051445f41cb84aa1a942a981cb1e154a5612b8b7a9e17092c78541cb8e0a1ce40e582a920394a4626592908333)) (q (ReplayFast.packedGroup 6 0xcf4101823508a23dac2f58a8c8203476c4ed80bb038e28ac208861d089a10a45a48a1501d2253408084b5143d06460228f29059227f42ed809d23961d740ac8a0508f628943678ebd1bfe0d640c889db01aa25329cecf31069e03042689098a7370c3c180822ea73311bc802538f84e23ca2946c4c908ee014c808508b8e561f22399c1591cd1064e39587a68007051c84581650006064c3998074a0cb126c24e9064a2b316cc2d7820b0a912d2e0a38b4aa20b45ac9b4503f899244149464fab88a63c02319c4ff251d1236865879c8523093c7fc4219891a122c09f40bd85223ee202ad15b0b8d004e31981f9043208743af8037203a06e402a80bd00253e56329867722b23eaa7afc32f23e137fe1a28dfe9ab70b64197831a97670f3481f48c186f60da45d948bb8dc21a9a455c60f1f2a4302453c3e11efa4302450cf5f1ab5227e44f88ab11420a9445348ab855e0a8c460489f9176227c15488aa976f0d6c1ba836d176d113e18183150239023e021844f00c6023a9c1cd1325cb085405d52d18a3e02ea0cac693032905de35c817687eb096c1fa51d1848e4742868c52521a14aa619c9382a177030485d51f987fa4aa2248c32b23f104060808490a133026484c45a188ea1682808c24b20214b0e32f846ca31b08cc4c2518b82ca44f628184990996314c89e92c30f39454e06090bb22e544c627e84cd0f5d41f623b8efb0e06002c83e512d816a448c81d5105882a4b9287bc037231543460de85410ab943367f180b5220943262ff8532a0d309ac2c7501f9f120a52804c5af1f123e6a7f4d00125a21c6273bc0151cee10ba7f3c50922a53f561ee8ebc9dcb2a448154ee3889a486423f85db0a153a26777922312553a1e02691809d0711e48644e7b88a611fa73bc445180640e2739c1712012445271cc1d120d1380e00c901e9b9b0acc4c24d63936626dc2b489b09a0313248664c8d899613dc3fbc16f0fed322e7a686290bfe127a61cc5a9079a1a8a10dc32104352fc600c80210119006e011801b0119180e747829684474cac56e822288af492c0cac6031872065422b46038d6a1aec3578bec88c317fc3ff41958d9a1ae40ca44578d6a1ab45f541958d8630ea0bbc6ad0d6e2f8a093c30d0c0612aa05dce891c723a0c2308e0302ce065473d8d6308ae051c05d871d1ce63a1c0bb8d0117e2373409391cd1fd24a3473b41779ac6115c6468c8b1fce114c6e68fd502ed39ce7418e891c7213ec2308e03032a39ec6b18457208643dc7398dcd1dc639dc26fc15f21a102ee7448e3908c202ec70144619ac6065463e8e7a832b3a2471c8d63032a472c70141959d0613242098457028e02ec23081271b9a3b9486b41279ac643dc89840bb828e3a0c0b384fb0992358c0228727111e3c9c8c681270326065426f92250176042c1af8497271e03927e6c7191f99414e8b78069089212043fa8f2f020a414c89653978b56082c86c51b589a246d2816d05d205a48ca9cac51d22f14e4e0218f97085e18a49c8c5110a654e3e0af8e769dc7059494b872f0e5a1c9477d8ee2a71b181424d8494a7170054036903d08614e162c38480a68715442dd9294a53f174c90c4e8b9ea62d3c21a4e8982b2358a73fd0ef0072014c9a1445788ae373423b8e8288af358c74184751d1239fc0348e8b1d0e115c7f187f5223a39cc0b1916502b238e493e8e77253e380c0ab8f42a2cb4594240529f88a234040a3844d21be39ea745ce8b1cff4e1473f4e8b9d1638e404b8e8308ea3a2484487f5253e380c0978f431ac54d7e44785e49d17025c9c28e7f00d21fd47478e8308ea3a2484485cb11263e6c2418e8b033e06949af8d6325fa4ddc70181491ced4e1e0a18f42a70b11bc741529f9ac643de9c293871cee4a7c397872d0e4a0114794824521ed4e262e58482a70f09b479b91a5099639ec86f8d00a53f46a473b811f012e06241328e7307aa0d1494f840d105a277c96ec3530cce4b7294fc5d5090613d494f8e82a70b050c0a28e7721a2358a817c1572381145e10385170a913fbe7f785748f97091c3e547f788ee129481787f6a7071bc47c852b78de63e42884c6c3256d086e171910904354a8e322864d0bd60c0c2a347598c6614343ac517381824a8c04c932b15ba2a440208fbd22e60374088831b044606ec0f780330c5222628b9c0c1152218b4942849f091645ca995c5e726552b7630185ef093d0d8e296923886bb0d8c1ae8add15ae0d6c56c4add86da0d8456e51fd809647f29c0c0f901f602ca9bfc6ad13f9409699b8a268abb157428d4e8f9e5e0f2c0594d6980a6059481280031d1d1d2e4cc898d0556261a395c72b0e9635a29bec2971e5d4d1601f9344a6f70b6c16f8171029a04e29a2c2d905be04549a253798bde180c16c82df093e03aa9bbc15d21a14dd62528834a5530b6c16c826325514dce341826e8f7b1ef43ad5045812e411263cc27f18f14dbe097816098f309f463c52a1809e09a4950525985fe0c3416c82df24b14a6e77a929aa6db043449c535585b60b64997c9cd13be0d944fe52f786120c3416d82df2573061409c52a98d060e828bdc25f22f54a8616e82d90a5a07c28bdc22922f54a4e0268032a19b43343c35113851e156c889528f82ce133421d504580ba41127d7c3591f5e1dda578caf106ca2b7292cc11d01c5) (ReplayFast.packedGroup 6 0x18fe32f86a08ab3154c8d1455788264272278c5cb08f9128e04b8f2488b31fd40598065095d090e5488fba8027004c1128675008a42d48e58e27008a42d41218ed88777457477a823c8487089402290b5239602740a1801302b21d74794824509e208e40b392d7099a3bdc392879d0f5648cc1218e8124563b8c73e424389fe4b5c39287ab1dee1e743948705099a059c1a281b91f0e08f412184590aae156494384f30c6a128c338867324560eec40187a91972327c94f8ca6824b11bc09244f1847219d471d8dfd0c7e19c47368e610bb6132c0dc848309ea1ddc7f887291dee1c94382879d0f563e1c121922b1cd61164729929f09e2129472d477782c605bc6e18085016e1fd467d827b1cb608f49ac921a844b004c022809d02863ca412291cb0eba42d411c81591d721ddc7188df50aa606e4265866f1d7a176c75b82250902120c27a87b91c8a00ec89f47b9a432114c723843b19e908960b18225016e1fd413d8e47082a4e623bbc75d008a472c00990b51d7238443378ebd0bb63adc0b3809d02861ddc90c913d1d5d1dde3ae8045216a3ae48e58e1109963adc0b38eb3082a11bc9799232800f13fc266816708de4a9c81687ab000e424a3b8c419082e11523b1c49d22f11d5e2f48f508a27144c0e0473d8bfe17e4269465b911a1f047f74659868a37da31fceb9068a37f230bc03b25d5183e26593088bc3154c2e2c46f193914665998b250b3a2cd2221c6f30a150ed601881c10bfe17e428c9330864317fc2f5849e80fb01f479742e782d60594710405580aa1902116d15b0c8108967248db88027472c0228f290eba42d4150809500261a347ac86ab0bb60c8411282e70d1e08b44219126845b0a8434686ab05ce1a3c122822d05760ed2173c6230c360b9c4f58a2905c30c7c17043b58d1a195c32784430d5617141da8851224d1716410912688870eb41d789bc845b0f4c34685db05420b4411682e70d1e1784423912685cf186c31389d8845b1a34355831f045a1a3c311861b13d628a4170c77706b21dc430b422d863e09ec34686ab045a1ddc1ac87731d723e6430b82e1037243142a98741248508b6414912684271664109422586421d7402290b50d1a176c35591cb1eb2027411c82a1012a089411683d1131643043f2875705ce071c7a989e6845b3d6422183290d1a1aac2e288250c1e1a3c2f686070bd619043f587d90b8e165c116460f904a449a2e2c0d50c4e1a3c32d865908da1204012841701124d42221c68d0d5627a442183d113ae189c893868e87a30ca41e8422586420ca43ae8045216a1a342ed86ab23963d6411c82a11ebe08944f489d707a3183c7d7422584721d747af832107a6011485a868d0bb618fc96383290d560a847a98443044a171c3eb8f7b0c82430430589d2844b1d7402290b5239602542cb82250832449c34785ed0bd608b62699332844b1d7402290b50d1a08e47af8f2905760c841e985db23963d640ac80950902089422a8417224e3a2a112c08508a605fc1e88225260e4662112c22d044a226c7b2888888871ee434643218eba011485a868d0bb61aac794823905420c8415d82c51ebe26fc4fc89cd0e7a27ec86087eb0fb2171c2ce87b913fd0c863ae8045216a1a342ed91cb1eb23ca411c85c508860c74195832123e2276437389cc8b8b1a3435582a1131a26644c586d9057a267c4c383b90caa0ed2221c75d008a42d434685db0d56472c7ac809d04720a840ac80950b8a277c168873d13f61d8c3f18fa508861ee636b8482888727e441686ab13fe0ee432a82130b3227dc85291df088627cc276897302fe0f2c05792d30065110e1f380330886041c2574763a18219044e6860d01c227c239ec68d0bc31b9424145c58eba011485a868d0bb61bb424143b58b3a084e34b85c703231f64403410180e20472009c101146a011404e8f2904720a8450281911462004c4ce82bb058a27244fe83290d9a28c41098a2d04060ed43f587d90b8e165c2ce854b0a8e28e422885f91e9e1aa21dac641218218344ed80e11429084e0fd859b0769004e50281911462040451a8045013a472c794875d216a08e41508159012a0cac1098a2d03f2004c15e89c90b360ed435586cb0a1628921dac5c70fae1eec7bd853f0bc21902009c75d008a472c502819104220ed44f6809502b208e485a8f29013a040451a8213145a28c405d832b1096091415089fd05a21b3413d81b9002637ec7088e271c4243143b08f270e8d004e1d682d7068a3ae41f085530ee61dbc39e801288173af41a28e2a876b3cc41e2934a8427084c1da4191820228d442691cb0eba02540c892dd13d90ed6852832b042218bc42682a1146202ec3dc85c5062a0c0c187820d04163cc4063803313920b4479789ed129a03341da840b02fa0b5c4ed86ab13021d8c86045c58b8a15223dcc84d243211042088033145603340e389da8b8b02ec42685eb0a1e28ac0e389db019a3d84019832d088227f436685c484270a840fa81f713920afc15e8a3113fa1b3405d82130b8a114490c8d29253a34622e2cf4b0a9628ac2cb8055240504060808a04858f071c05d410184721d748ed89db008a3ca485a82a102b204044ce82c705760b147838a31139227f418f8a1f145a166c7aa8a2b22f248143dc87b70eae1f5430b85c70b8a0f6495d8e50943f)))) (q (q (ReplayFast.packedGroup 6 0x195430a859d0d2e20147bd9201156204740438af683232b8c06a84e910fe2c2c10f8133077a14746be8acf18120fc40d68a9f081a16543558c23032215b46b94191959a2b1c2ce83270ad206442e143f181ba2afc56783f109aa308e575823b159530265718d7d049213a406a895490473a441258eb885470a8c4a943bd95c635f406a84e904ba04cc06e83bd157e208c0d683f307e21f7425e8c0890470cc493381d901ba04cc27480d5104609741898b0b066204744f780811bf930265748b1d06d22b22567cacf15aa0da455a4c058c1a184458e4b0992ba1f748b44b01897a259a571c0d51e850fc657183f116112b0675c82491ae5260e06a8982953f06b49704983826609741e0920689d309741e081330286481c27481ad1a72050c12e907522d513a60a1825d078204cc2749207130634e254aca9509ae13646044a95980a136c6114a21837a18124f7c2f70192036416c8a292626118c232914d194d260e0a184e9066241d408e495f80124012107c143041e327245ece91029234da443cb5d09b62dc2274c133161609741e083f30fba03740a1920709d222160ac887a89d3139c3ff85ed0bf61a2c2748a0b09b62892274c4e909d628dc25e8a1689d325dc25e897e89cf3a2c274898309ce25e243dcfa71d6d13a627484eb14410976198821f080e44cc09981a1034e481c0d68b0b01ba21ec31b863d04b921fe585821f0266037419883bf080e44cc0d681a1034e18f431b920704ba21ee0ac89ee90f302cc14a480f83420d9e1e0818085930efc104913284bb203c54b88bd068a31fa0bec1a102f9087e12e836708f60cc410f80dd24ce24ac06a8f4305923c8c771896290ef21e444143f186d22b021b3c331019203547a18367059204cc1f88405023a02140be8085152a35f2439c06d25b10fc610f91f323b603547a182c907e221dc4398da290ef0f0c991916c90e7396c35f86ad16350fc610f91db01aa0b244b3421f8592035410f87dd10e60fc44b3487381aa0b2406e895c90cb032406c82bd077e28aa1f8c4bd07e20b2406a8960901f2b8457484bd15c50fc610f87dd0662037416480d505ee21cc12e81ad153237dc043880f145211ec43d421f8662037416480d505ee21cc0e180c901b209741508405023a01c4043808123ba21dc1f886f50dda21ec019886510fe221c19584911eea087a43dc0d901ba07540dd93410c7a257a1f8c8770662037416480d505ee21cc12e8405023a02041f88f4310f228a40dd8ef490f321c425e887890ef09741988405023a02048ee80dd0592035417b887310ee0cc417b887305b22bec4418b07145212c40dd8b010c7a3cfa43bc25d0662101408e808107e2032406c80d5059204cc37986f50dda220c5748b1d145207545648a2b06d23262439c873229a21dc25984b1110a4adc43d4a95952a354a43ac871110612cc43a436782660cc406480d5240e06846ff817c85930b240a18133240e06841b342c98592050c54f8c4494570cc48998a2b262a0b32622cd41029235f254fc0d9013507b60dd81ec93df0c5c1898c45029231624f0c1471b590b26164932302860d9c7a18d3886cf050c099833105b203247a18a9f15fe3bfc899425d82663a0406a825d07a6256c4f7836713c12a566998a951a813bd6633913284bb0cc477a8f6101aa09746be4ef59d02036416480d5013635f474085e70c4e036416480d501360324099833105b237f454f91331dea3bfe90381a124e205f277ace810c4e04cc06a80d90592026c6fe8d39035a11fa55fcabf15c20da457e4ee3950e3612740c485002606b406a80c902660cc408e808502fa481c7404e8b944e2864276897a9d0334e44ad4e5b96322c7435a8b209c93391c72581471c21391e0a581491bf537fe042811c952b0d140b28a949bfb2bdc56f83691579235e2c89273221905f61e0817c917b2a5c75b4823904622f446b8367110d37de0408a98994f12543348604961718e41e19132960710642a44ac3877e18ec105913282fb4ae40be4a9f87820fbc9038d38953306b408e46918d5a2dca1decb0f15ca0da45614287840e0a1a099c331077a04cc6538f60850f08345144133877a0cc416c80d515320d3c2f881331f7a24ba107c4db09b2282a099c2871ede0cc41de834f1eca2a7c20380d515323cc409980d91fe60b642f8935b0cca17e47d0916d0d22083c58182c90ba246ac7e04b038b661512143c331077a0d3c7b28a9f080e035454c828703092bfe625814b18b12a7e0d081a715330ef454c8fe51e612a66231939c952f2a5c54c8aff09da2c2a54cc4eb09d22c0a54bca99152e139c54f4df580ce02ca05cc067050e02e26e1c0c901b2037451488371066453465cc4b11069329e2f4834e993f32744b084d512b932764b48a1509ae289259acac11596135455f469183761a42592d09724cd28ae19882d9063608040fe8a2981b248a23aec2010eb9287e32983b92236200c12590b693ef48ac82f905c93cf44ac22549d993924c324e9c445088e143c1068605207a13442b19170939b12741bc49c980d2459488e494d80a6029a44dc16b269122262ea8eb89097050c88047d58ab602d414791131e9602dc2d98eff0b191ee63228eef0c3616323d4c16b1d051dde0ed8f5e8ebb07f401947298c161902339c2a1060a0c54203822f0e95) (q (ReplayFast.packedGroup 6 0x47c2cb880f052e2a740fa81ff02da2abc195875e88d70cc406a8357071e0e041c6838b23ba037435586f50dc2135c2358ac915962b343048653077213643f18fa50d2e0c9c2cc8ab515862b1226ccac924022a841648abc88d711ac19880d506ae0e3c1c0838d0716477406e86ab0dea1b8426b84d91642139c3f184eb15620b2457b44e78caa0ee47d2823b0d2e2b542cc8ac316291366329856b0cee30143048afa88d70cc406a8357071e0e041c6838b23ba037435586f50dc2135c3fc87fb1ef61f6423584d909d6124411d8ad31586139a275c0d50d5603748ee838d071e2c741d58afc89cf0abc248856b16262c7c2cc85c289b32b242488aca88d71fcc7d282d9066203541ab838f07020e341c591dd01ba1aac1f686f50dc2135c26c846b159a2a841dc911b1de6166456244d995622c8477983b90caa1a5c2cc8b1488d71fcc7d2833101aa0d5c1c78381071a0e2c8ee80dd0d561bd437084d709b22acc23583b922362b0c2cc8aac89b30cc406a838d0592256a26bcab915ce2bac5768ae115d215ac3288c050cee1fe47bd8491154a0b2456f446b84762a8a143d133041a0a1a219c2af06560eac3f5873f0fb210cc5d48ac317aa07e410e8071153110ce157859d03ee170c1278c6a87ff08ec5d843e981aa0e3c1ab83b90caa097488f8697023e203c28c8b331586166459843ab8c1a4802151c6550eca097488f82a3165d0b260438a988547047c4074121a29a04820e2c4df247614e20bec3c3069904ce1df82c92251048620b841d11ae14e2040c0dd0101020e1ff81c50545020609980d505e2020406c843307160e3404d8ee301aa0e3c1c680fd035a03641c5809b010210cc17880c907020cc408e808302fa481c1d58d4d1a6a126457c8b2b02422f2a1d5ca0d093234ec698814702ca2a6a0c8d207194205f47dc84630321080612588a082d300f404d4083810a01747888f2e8103477406a838b066208040408a9908d50206100808101aa0e2c1c68381071e021c041809b07fe06b423d80c902d20fa404282cd25720fac633886710d221920b4c331081e0eac1e083c3077e481c0b442018402135c09980d507160e341c08331035a2a6404191a5247211ec06482f111420fa40428ee3257220ec1f58c6710fa28aa26bc0d5071a083e1c7820e81fb2a5407e420181aa0e341c78201035a083a1ffcb3507fe139c5d043ff89b613645ca42a3854613ac26c84d5154d0a8e5b28b7109ae2ac2100c2a1010203541c5838d07020e3c198811d081e0364064808707560f041e183bf013604e410083eb0546255a100c2a102d1020606a838d071e0cc41ff811d010e0204100820e89d7221c55444e789ae2e6a235c9af136a12f44d5420181aa0e2c1c6833107fe036404d82f101920fb41fe8381071e1b8437a846908d6118c1008c672251080605d8f2f25720802235c0d507160bc405d838d01b2026c1c08ca1040111a640591ff113d0a1e06a82f5019203641c58381071e0b6431d8ac32266081c1f884690cd22264143889f101511a623591ba87e311a4231803282d326844db89a5136a25bc4dc89850c121ab40b441bf883a0b648998fbd037e00ca1a3c1ad20f1087e17881c1145104ce16c833101aa0e3c1c0838d071604cc5858347043e49a42ca84df05e232842ec82310176080610083eb87e2350210fd269035a06841f58ef907fe04f410f434782662c2c06a838f071649a41c6838120f206b40d083eb07fe04f4899821f8c6e18f42738c7f19560d1c10f44e9862e49c2099c0d507160e3c2ca85d902650fc60a38d52826703541c7838b071a0cc406e81328323019c0c841338b2a0c3c099820f841e327a1a3c34707e204844b086c112d10fc64f686c113c90d1e4bd86c11301087e4b389eb024225fa100c95312c607144aa4191861e0c5c0c841fd8a0213dc6ce4191812e44a47974133835a1bd420740fd961e2be426a8b0481ab087c19880d5061e101c0d680fd01ba07f410080d9019247740998033106e211425e8830826700ac6e140fd8662087c06a830f080e069c0d0813301ba0b640c8834723e2036406480fd240e3d0c45e40fd861e101c0d081a7240e06ec20486eb0dce1b640d6831707e20fcc274907f01fa481c44240fd81fa139a274c83700660254427881309d621ea1f9c84310420aa440c43f1861e0c5c10491ff106e44a441983bd897a211a1a3c1910662087c06a830f080e06b406e820e84bb0edc1a34191a3ba087c06a8331061e101c0d381ad01ba09744b040d58662064431380d50dce3e4206ac21f03220fc41de80d509d203744b084bd12b90fc60d686ed08190ef627480d5160e13a406a80dd04bb2c044ae419187e204cc585825d09d22b8c0c883bd043e0fcc2b6811504f210342ea86f68adb037418981d501aa21dc4f780630ad90fce06a80dd09d20974198811d07e62c222b6c0d50782365c07e8a9687e30ef419886211f221bc424143bd8322260c06a84e904ba0f0443f8b0b043e04cc0d68a9f081a1aac3798957066203741d590cf077a0fc45728a9b16222be45868c0502d22aac0ed939b010e2bca1f8c3f112c905a616b862f03ee0cac90087e31f4a1d7c318911b02d205b413f8df287e30cc406e83ab219e0ef44b585690b3a0c9c40387d90b810ef65758b2115aa2bf45878b19163a) (ReplayFast.packedGroup 6 0x254c4b282b312b1136616a83b11e120b8a26bc3391f2111ae1e18f9a88d30f2c95242e38c260dc4171443380861d743f343ff87363dc2083c10722c10906124824087db125c9ca43e981ca03a41788160877313f43d743ab8aa217121c7c55508e21e621c6c55108f21e62164c2510372147c2a987490c2e3c843c083650ab10ae6228897485471b5c2c6421f838a323a10ec4c9205907160098c6481530694059407d8152323c03e82470176071404f8c64838b0714054807d048a0c2c17f82370439071603e8245234a3192054c07d0bb2004c054824f18d102a600985d918d2176c2ec85fd0bde1a1c00985d900fa091416d82d9038a087416583a10151087630085ef05ba0b640f481eb009e14c20e2c013189902a61288c5680fb319400981c519620c240e280a906160ae418481c501520c2c1648c8f00fa0bfc1858237043a087c151807c86570a5c05b42a38baa32d418485fd038a01f42ea86a3191e0a8c05d421d843a4ad203ecc650152025c0e286010bfa0c2c18482970aca01f465680a9061207141858297016e3cbc00a809d025e131c0548309038a0c2c14b8f2f002a027405b814302c6453c6478cb11946320420a84710fd90b2614b88e2857300549be40a98152323a10ec587267102a610e80a8856b035c048421d838a17da054c2b5038a16e4185830905fe0c3416480a90baa32c463b8c3f195a0a0423c900100a643c438c871f043e1f043a882b918ca0874023851d267215dc806826706be325a054c2c9038a0e3423d830b06120a742dc85ef05fe0c346588c77187e3e4465a832b00a615544e189c70d6e02a21c6c1c506120c2c14e832b13810b268d782c9038a32c463b8ca301760e068e887050e3e3caa1a3c27313410b2615a830b0612071414e82ff00820b2499c8587068e32c463b92af192e0a04229838d070246dc203438d85b60b644dd835913790e062fe85ef05b60b645d28ba706ca1a3c5d54347856a010499c826718c90ad60e285b906160bfc10885f7046e46bc15a432b98f232541428c72856b323c6588c77056a328a164c04125690ad602d8473050243c2152c32311550a8e0e285b906160c2413f91d1052e2cdc59f87410b121d3459e86b3056907162e585d303890a1e7858fb10fc109762268f38838b173c6328c8f239a071211dc1bf017507162f785fd0d120a8417f8309081232d40e28c9682bb0574801421fa5ca0c2c18482ff061a30fa10ec0472569083e22689d883eb276c1ac89ec838b0f5c9aa41bf84fa4a6c3f8416d944628943568a2681ab105c20e853680ff03541c680dd00fe083a0b4c579272104ce229841082431ab44cf40d9877e0b0c20740818d5a26e203fc07f035a142a03fc1ad01ba477406a838b07021aac1fe86f50dc205b411d807f09b6020406c863b02422ce45ce8b99170e2e5c24883b90b3247ac3f1412189b60e2c1c0838f06ae15ac0998c9302d249cc6508c7a81b302040b6807f09b608ec37080d507da0ff435581ad01ba47741c5838106ae44cc0fa834700e203642b5813302d204845a18bcf032312441958f84824306443048c170242447c60587671586200c1938bac8323194c33b8f950ff20ee47bd8c1709222d9a0b4c1471a92137c7214133855e0a945b18b6716862cec3048ac3143e16645af40d996722e745cc8b8709220cac328860907721f8c3f587e51f4a1cfc3cd8697043a16ec33b4081835a0cc408e833101aa0fb416c8ef302da01fc26d80dd141e03541c6838b02d2032406c833105920b640b6807f04761b8435581ad01ba0e041ab808103220faa040c16909b6020450b8bc702430ee42cc911f0ed6446a040c147189501fe06a83ed07fa0374040838f06620484482890702662d940ef80d901921d74899822f0be601fc10f413381aa0d5c1c781ad01ba05b4090838117a21b8460c82a30e76477460a838b173608ec1f68331055e0cac08e8071043a07d40fc91330c763032090c23b0dc2035435591dd07160e041c7833102422e245ec8bdd026610cc5a2413381aa0e3c1c0812106620b245e441218dc203541f691dd071e048461e8133226618f42598c2082670c5c06a838f126624d41c58ba306620364064813307fd048611d816d0dc21bd406a83ed0d5606b4040838b071a0d5c1dc865504ba1f8c1d5869710061d9c88f8147050e06fc899812103fe03642da809b1aad06fe31585f318960bc40e2412181aa0e3c1c586f50dc20fb41fe8469035a0cc418b811d01aa0bc406480d90dc21bd41f681ad01ba0204315838b071a0e3c19882d9037e04840e281330b6a355a143c6e10dea03541f683fd06620b6431d8ef3050d0eae8ee80d5071e16742cc83e907562ebc5618c3487d303541c78331145a0b645618ef3167909763b28fa507d108ee0b686e10dea1aac06e91dd01aa0e041c7835708d608ec3f187651f4a097426d8c3b07d22f5a12ecc13179a195488f825d023e203c596446b986e136c607423b82da1bd406a80dd071e0cc411d846b09b62d841648bf488d71bd45bb82c917fd08ee06a838f01ba1bd411d86ab240108ee3068609182105b606a8357071a1aac1fe83ed0dea0cc41c783810716477406e86e109ae11ac58b8ac716362c64329816d0fc618249008aaf05922bd20b6c3b90c5e0b5c3b28fa50476447c8ef869715a2))) (q (q (ReplayFast.packedGroup 6 0x1844485891f1e6a18d4243850d11521f7446582d5038e0b8c3aa875b0e121ed4336852081e31ccc363861d245a0634481885f143e285a06dc6c30e6603c41ef861f1e6a036c4de847b11f9036e39986c708ca106450f838501b6245432788bf09b23db40c685b089b3165c47b88a311de23cc47888d10b4a184424382d70eb223d21efc7330d920f7a078c6c30e661b2407883df92223cd407ac0f5121e063649389e481eb14744528031003a1f740f782c7118d03c651186c30e661b1c20e841b137a230c44b8a1f075e242c31a80f509b2246492a861d115248b47b1832503ee0a9c42f88d3031a0b5c1af80f107bd136639986c71e6a22a43ee832503ee232c0e384d8924f161c4ab461f882e106c30f4915879e0d3245fc8bf0ee123b64f788ed11d21ac446d49119222249c368891492231b1c3648910913318e432b807d1131255e20e841712ad288e23d882e91cb261447286c111b6288623d88d88d871b0c3994a1f8836106425445398c5614e230fc61f093d285e25a890a9253248c49486ad124d283e2328931877e4c3a179c41d082e00c400e84110a620bcc0f449179262283c48b86ad1229283e35b86c1126924c649689310d62244a054c0250151283620e84190b4e3bb24f7c9ef126a1af448a49ef8d921acc48b495b92b624b4367891493db1f64481496b92d60a1413f8dd287af0f5c74683dd1c890f5e1eb83d91c79279692a89e48d871b0c423495b8d861b2448945b786063cf218fc6390cae2262171c31f05c50366232895b066a03642db49eb91f223ec35688fc93cb107420b8031003a44bc4edc61d0a6d271e4e38d7893b3236447c86c311f5271e1268d5c930b261449389230d8623824dec9bd0d761b1c49a49bd92521acc4934985930a23a435f88e4930b1b34363892c901b1ccc42386bf10991cce3998da2801b1c943a1800c895b106c20c8847098612dc40684ad10691536018801d004a00bc41b4203840615323f5c83f0b322142399c9850e661fac416801d1e52027485a91d28fd71ccc3f5826504da271a399c013130a1ccc00e809d1e52474c4164733937a1ccc8e48ebc8e6708e439949bd802626f44e3c7331d7926f600e89bd25611cce75583d50e6526f600989bba39a09c24d8c01d1e520e4404e49ab905a21341b88824930b05646d148bf803a00948ea43bd877a20da0f1c1d503c600ca43fc3051f3d212e85984c48fc32bc41ac837115d5194e2ad86528f47420c45f412589fe04921d4c25f24a101e62968d85093214ac28e84210efe3c9c03c8d530a060ea44c244dd9cfe332a1d4cd85093210843bf8f270752050c9158d968753030408f85031b0a12646cb922b0992052c26e8d7d10fe4b2433582f104d20e9c24f83a90692122c8b9892f027501e62968d8509321474210878301261dfc793804b0a561f8469989a51b4614043d181df00f239cc3ef884b1a811f7e073930301c501e61088c6718ca042c08a8117199600e403c80511d1e3cbc0ff903a8f47319c63287df199600e43d18269233e26c401181bb1d1e3f5a4d2c5d51eb91f862968d850932147421087791df6104c4d28d71135636842ad85cb087a363c9188ccb00a61f8423b8d969363012c178826902b62a224d5d0011e56332c9188d8e934b1dfc793877904be17646cb84c9265a13dc88784dc930b35041f591008f4735f43388d9709f3132427c87a2930725bc2a2497589921e8a4b7c20b1e9616ba4b5ce9904fa379a4b4cdcd1365259e18785491f1125968ee8f0701d1258e29b825f0a61258623b84c920212576992901288d30cec234495b866a0b2c7d1495987a616e4159874a92af1874298495584963522344c6891c85254e8be8792926710a4314875f8916127a1e0c3c1077e02da078c0f107621d7a3bbc3990eed069e0d38894858b0cd41628406920f0cb41c5840687cb0ca41f28f7d0e51241630e92a891af009c00b80e2917b3e648fb48ab865a0e2c20448a1821e01fa44fcfa92501082e2d7820b0b65221e296858e910b145c2a4841d006521fe6a092851af921f696889b090f7238c0ff922e8fb708043ed8d6490470944411442f808610ba3e3c4cb029209643e384e090ef12643d1486b8d060bc4134919c88d307fc2344867836e4b32432c67d0d0a4104296849b14421f9a427cc25184e1b0c5ef48318a963d9c1068f2e901f1a544cf480b8c7a18ec2224807985630b43618be48b9b173488c48038a824b3a3fdc305060206123fcc301060a067c09681808fe70e845c18e908fe30cb419a81ee8fdb119413687af0b211fae00e8f288fcf09a48fe47e58c5603aa3ecc625093d1f5633c867f11311ebe33e868511311e6e264866f20ed1e669cd8f728c43085401b86208ed7449c4354767861e0c0411b4765878206123a6c4c908ea43fa3a0c55b0b961ee239fc26501351cee264932c8e2f0a141278f028def113482946f3a6b60b42351c68904923ae2344c2451aaa091c71d8047256119a6747818080db01b42a184488ca7172c2d946318992406c1bb84dc8c5f19d48778499229518860298c070e2e3c6a30ac4c9204219bc27c85c3a1fa1f122cec55304a22dea2bbc3fd0df115b60c083cf0b6a16cc28a85488ab314b483290408a331764791828f223a1f5203bd22100ed13ae8778fd30ef1139e209930489b7) (ReplayFast.packedGroup 6 0x45340c6814f0dde1bc411691dd1692181c0d38cb9114a243c46388db03f2071c0c841a781aa007401280f30112053c3e6883283230dc410d414f829e211a0c6c0db05ae20fc20e84190b9e15120a7c14f01aa03cc018802f003a009441b8089229a12dc41a414f81aa007401280f3011a11ec06d41338a3e3a9a079c771105d03c60f281da81b703c40c680db01e6477437c40f381e2063424180f301aa1b6c09940f188ca036c078838b0b2226c407981f7109a088c6b940f181b60cb40fb814f1eba2124078414f81b60cb40fb8407062201fc18e40f381aa206442680db01aa0b1c19681f708ca210c1f982af077e2074483838b219e16340f9814f1d7220a41b5881101e6038426a8832829f0074798814f04e904ce40c884d1086064442340db81aa036c018801d03de0b8c05d40db909a036c09982f301aa0b1c00e802505f6022419b8f5d03ee069c20383bf07e5069e1c881a685e7007404e80d502660b1c232841d0832120c370896f1306210c3f58da082670074099809d03ee35c2099c0d50266069c0fb821f0722063409f82f30fda35c2179c13303ee105c20891c91ae1069e232859105e504ce0fb8e91063a04cc426882506fa2042099c1f71d2210644d581a7061e283c7548f4b034e0f0c099431d81aa0074012808905f508b630e801d004a08b217dc77109010b8e06a8819104a071c41e402b88ca00740158025005e106410588850b5d0b1e40c8843056620b2116cb490111088e421856b1039076e20e84170a7104fe31b86390df104ce3f5884281ab0bec20b841909021154193841908360bec42680db095203540ff84810d5607dc20b8087027e08c4180831d067a0cbc37c866d03b604cc93285670d52165c1118847045a1702111c92305c6242a0edc2fb109a11942c681db03e720f42b4884283b7106420d84a91da64dd476c413f85f61204043832701aa07fc163884d01b6120c28481f708ca107420b801d004a00bc0f98c1b1f1216bc34d88790db604fc8e481db0b22088c0ef8f4d24c20fa2111c41d0062007420d81f124ee46420edc1c303b6077413483af092215a46cf41f3a45e0a6209fc22b03860bec19380d503fe213406d84830a1207dc2328417004a1be431c83cd12420a5443c8163027e076c0ee858d075e12442b48cad1d92399405e90d51c4d04fe06a81ff004a07dc1e68879052a24847d0863905f61204043884d01b6120c284846508c600740178f290b22088c09f81f31a722202111c22b082e00740b08179017a088c95941f388c600bc0f9813f1d7234e42b58868875f2384491910911950c9e17d8483109a036c06a81ff058e07dc23283bf0dc216bc14b42c7883a2c0a101c9252181035617d8465075e16cc101884d10a22084421883f0d5e0c9c40287bb1ef6481441e82c7108e430441281df0c5603521d7c84d01b60ebc37086dd0c31080e20e841904050ebe42680db05f620b41d786db09050ebe410884305560ebc232841d0832211c3048f6b0b611826194860901b61aac1e4882906be0f843b98f7b0c810bee426841908360bec23d84a901b61bbc3318857108e036c37a86ab11b223c425988ef01ba23141b882a48cc723e425d88f08c6b0c1418a823685f70bec50f86631e0e1c2442d863510b11c26384863509722402384c909097e23fa331c7090cc62424261890c8e13217443084b710b50bee17d847e8d8701c422a466d8c2618244664663897612e44894635896a12c442e461f8c5614da30cc031003a0094017859b895a20da248c91d11ba246c88488c881e3036c078893485f7021c3b842c788ca107420b86190c3a07742c8853083ef213406d85db082e106492781f70452106420e8f6b109a036c2ed884308ca007416382bb103a3ca42c8856b1b3d0b1e41f884308ca105c00e88210b62166c6d090b508223b842b4883c83ef0a8440c884d01b60b1c42381910bb6210a0c8c417083216e424887e31f4a07dc0c88071249d07de06d86ab083a106417d81f703f2187c410883f10a23bb42cb911a858f036c8ee88251032105c018801d004a10642ed848108aa02245a4861d107a07bc163461f883a10640fb81f910423bc441f4619883a105c4ed4611810a21ea172c61905c9169613191d8871f10541c7454d866e2a62290c375118114361e188ba885f114c217446b8dc211aa26cc48f23090a6e1e1829a81b719ac06d4487822e4bea22dcef725bd0f7e03388b4875b051c8c5437f8c6e4b1a1b4d34508b50c968bd8fd885af213406dc73301b60b5c018801d004a00bc42386c1106d0b5e417847b05ae1ccc35f884285c712ec42f42d781b6203449140db91160b5c06d88bf11b10b5e39980db11c90b560b78dfa83e707cc434836b116507ce1bf836910d9063606d882c81eb07ec41040f38a9a06ac40840f181e21ccc34980f31252245c23d89ea81e71ad4357892c81e3222c34980db0e6623a447686af1442238206dc73301b61acc42640db8e660f4c06d89d901b61ccc4ad83d308f6261206dc0db117e23ea06dc7330d921b0c06d80f113de244461c85e90c8e03d2078c0db0d86187c078818d08f6283447e8a1f187217a43278663245a191c45188ef11e6215c47888d111ea0c940fc861101e618d424382d7075a07ca0c6c0f10e661b1c20e8419137a240c48c8a1f1de2)) (q (ReplayFast.packedGroup 6 0x1e46060804b22a603aa3bac6ed0dc225bc2e442e389320b8a3b9c667069d19fe33f904a8ee33e848f2834e8eb71d6c5a6476fa5ca39023b5c045239d1d8e18a84ab10e51d761e791168eb72dc43598b728eb31b843a54755a0521d12334c66901651c96397872d0e4a3bec8a84735a14a112a1dac0290769023e0368f57011e08c418284aa8e67012c178815b021e2a2a394d2650c720d344b7438f871e08c20b9c041022a3f3c0a6911502e645ca391c4ff0e450b560b582d48e13041c25746f182e2080a377c1630dd711bc25284f7248118c627b86308dd3440c21a443988de10e236fd2650dbd1b9e24782fa8dbf1cf426985ed0a6d1b7634d850a8187030c06084d28caf195c36b868a8db3205442082b310551b5604c80c100651b4e80f85b08c4f09ac31346a3813242bc17d4699824a39021bed3831d2106f62528b6881a306f4025809707be4c4c0f7837d019a03442564697807240ca336c04b01d2428c25646638c4a193e191868a8c834d7c3884639861e3d2c7c446278a5a3c7230cc55b04d2221a306c09901820a8410f804f04b60bc42ef93130a4e4492304c1b108d206d2303c1b1036a11a4167412384b6048a301c2f102b630022f1d06705f5177e8da910324d50be6820849d0936419c29682f88b83180c797459b82b61f9c178811525cd16561b78d968aff3fec69f456b8976280a1a5c4cb25e104f60a8834b0279006600c91668ad3123c254454584c6451229fc4a51435057679b815d04e114e690a871889ab124c1f844ada5f243a2251c53d24390aae0a482aa89231cd48e1446d87da313a20ec1531b650f6620e8eab07b23a4212cc2590cea052c32d4465882a132487590da88c719d442a4447818242ec18e4433a2f21d8c404423f84fe08fa20ec3d51fa9106e0a589e08833052c0a38ce6882f096c99d43f381ba07ba0f1c32309a5007600e81e287d300742bf43e1803a1daa1e1c01d204d0ef600e8432875f00749a94107803a041a1c7c01d0eb903de00e80f686fb0074514435b803a2c921a9c01d09450ca600e9096819700740654327803a1dd2191c01d224d0c7e00e9128863b007484c41e1803a078217dc01d08d9031e00e80c68067007401942f984d221942c942f3879e03c2106c20d200d0b961268ff885c7450c21042d7899a1fda094c27f000a08fa007c55504fe092409484cb001e4c02165c66706a50b1e007918e8557155426583450e560e3a14dc63b265103ce1e180f2845b092c35142238a5a165210dd1cb1bf50836088807e840f007406092928407053490341fb8aaa09fc3c88fc483f30e648f841f7a0323e5a0f9c09909a2237a0f8d357235e48e4217923d1eae023a0edc6750f8d069e27a85b909050616265845b21ad040e00e80c1008a426c09d90bb030a1fec07c81030c5a0be407141918d661ae451a418d89424d5a0abc7fb20c6061207ac01d040e083401940f1803a3e6c961834c81b710542648fc681b31134223938b0889035634d86f88153057c6ef4031860a2bba015c1572499009621387c325050076417801d08f600c200ec0250e66007406a882d108600ac36688470c360c7c17f86d280570094399801d105a210c35d8850804b00c406a8465083a106c35586e90dae0364012853d0b5e064419480a905b2189c06d884310a21fac1d9802b07c232cc3ea86050c9e197434b8829100a0d6c7bd881d0e5203c2015c76f1f4a1dcc7bd80d907660644194802501aa00c437486ab0c82177c30686970b3200aa06dc0a901b2035401886e9003a0632054c03101aa1b5c4288191004a14f406c803101aa1b5c37486ab076603d406d80a90caa210c41287eb040503d60c886ab034e209407a88051ef6430207ac0d90766064419480250a7a00c406a86d70dd21aac42187eb10521a5c86088a70bc61f8c1b687b7103a14fc8fa80f4834f03641d981910d5620941948359114d064601880d50dca211a0c6c2c70eee036a012c03101aa1b5c3748025107d03c6078883c806300c424140a981aa20a442191f505562082018c0310e660354371861880630074054882d006220e2054c0d50c3602a20a7c39d1efd02a6054883881b72074158884281b3007441640a9803a20b406a86d10d7a210c44c885080631b3c423402f860e0c4c203402b882e106c4f6401d81aa007420b841b0fb220ca012c41d083200ac2a2401d8152035420e8031003a106c012802f01b21ccc06d86390cae0f0c0c688370322210c0a786cb0c0a186c423419181aa195c31c841d083601f4302861b0959063606a8f3301b5053e06a82ff043e0a8415784090726207206dc0d90e660354428814f10861ad406d414f81b2053c5118838829f1ccc06a86b701b747bc42340d981aa00c400e8025005e1bb437383bc81530354018801d004a00bc40c80a90536214406c884301b61bb4373859a81b7035439986b51f1a211a06cc0d5053621443758fc90e66211c41786b708f620e2054c81901aa107420c814f00fa3dac3758fc901b21ccc42380a901b60c7a054c851238e1adc7c980a91071053e0158a0f01aa03ce36c911681b7035431386230bce0b2c20e84191ed601f4018801d05361b7c36a859706ae26c41c987af03e21f6c45c88af115a22dc19181fb05ca1ef434c40d5909a0b5c06a801d004a03cc044807101b6) (ReplayFast.packedGroup 6 0x114c3ab81151122380c048801f00c20e3c7aa906d06020cbc54186a901c64d1c284815b06a2177413c88c88e0314247fe46ff8a52127449543698dfe2ecc38041138542087c05d811311b6365c1b484e71b090da6662884f25e9044e08985d924320da46c78d97199613241dc88b71b450da62ec921908a6363c6cb8c67191a0da46a04113822623744698d99199a139c6c348d38aa211e46cb8d851dc6104c24c88d291bb02ec46dd231107906c66c7805b1b3e35046be8c450aa206c2089c04d02260eac2269181089310c480b850f08910eae66581f79b3e365c1d58d8e8227013408a84532726044c83781f70626007c1b4873d05f5220687788810ef123662738d80907b36146c7883d1b2d234e2648952852311e414848d1a3ae109a466cea11d36323470548cb8fba488c07341138086114c0fb85f3022501ce01b8053042a01ca44fc357031205944b8889f137d0ad683a91a508a610bc91c81dd0569151e2299216889339dc2244291850a3c641484489889a3eb402780d92302149c24484ab062a151c60145958b2a363a07bc0f70239232678788c788ae0dec75e48c182d62302462cd71116a365a461c6211ae123060b28d3e8e2f02ec38b8d9e917f0dbc6b6446188c23baa45dc7810e0a0a4245cc0371fa201d245bc5091e4500962dd8024916b4c6479540c780c6114404591b1018d117622e87788c0f49bc62f4405880a43d499086068247055409144218932108222fc14b0932117a262c49909891e460aa879091670f746ca48af845246da004c27d00123c2a456d1c91c95179612282ad2476050c2f248a985421f6c13992e52319229e26f8e74914b39141298e3291470a8497282331331121e0598015090d215e42b82029133056c08b82eb230e039a20cce47083233d244bd0bf0cd1221614591209107025402287348327154c0c9473580d21fd433481050e6a0f0a440c5571b2d21ee266902c90f3059484290a69097486c252884a90e30c54955486d8d2a368a0c9c147099609440c9486993763cda401c3791fda1274401910290cb188c4954849a616112a421d1cd1d210b5616a884880171544142824f0372401400590228d430134495920b0d4203aa332c6651085217e294885e90230d3c332881090c3126c255485fa0ce1a8a42ec323169e3d4c8bc485ba64e47f20c9c19308c52166264907c83270d140c942c79c8a0944163485786923f5a42ac4c91fbd210e33382fa8d0b0bc4134926b02aa1e448b9832120960d2434283a68f230bc43c847e990864cfa3a9c5bb26860a043e487530fd1117e33a851f084e21543c0845f251121568a184268f47052c27d816b0f461ea2154c6950551032606480188b8719d42e1929490a7092c56048518c5a1d7c072481d90e60f9c7f948158d2a205229cc03b0a723caa2cfc96b0b3d072e01d81ca836319d420a84cb21e61c0c3c3879d103905460a881b0906f105441b484f8aae1de2426c0392101212666a816719a5211e27f87be908742ec92392848f7f11dc26681450e4b1c9494b41cb8a3e072c21340258aa20092277c46f19350a1e186830b00de0c9a004c2870f7e002496044a3894613ba41fc1731a8520f601d8821893240c47f04445888a300c4104839899211dc41c438d88260e343d4483982d63f747e64837871a3caa41ac069229e4c2c9778ff290670e5409c4459a1421162417d2e5199520b61f392d501d520a62f690c8904b05ac93e48239a02486a38fc71f01551ece3d992409007233c401482187ce4bfa40ec34b2152138a320c05902960f5432090f68e43477478381ee871b1c841c6481b8d1e2d3c297843490330454301422384be088a350c52d24cd18fe31f86a10cc20bea40ac27f05511f4e264841303f716f423a81fa8553155415491d08b3f0a644e242a98fa6167a153c74b054e256415442a793f20a9c4e248118ee63cc404c82fa8d8f4b6c363480da5ca34aa17cd2a105f113a618584e8840f02641034809812a173c2d482f3016d201e04c89d28ce70c4433946cd8ace208a100c56704010f9636683e4877b01841de44e9862a13a2402c6d91d550aa615489be830f0f0c0c347f78fee35ea3fdcef30b691fde0a48d3c8d1717ac2fc868a8fdb0c1c18b8236892b0fc424a47eb80323002040c9b5010226da3f3c4930c091f8e17483a086e324c41b847e18fc2378c72781651c291f8616a8dbb02ce36ba365c5fb15222aea362c6c50d951f667a09337204a1b3c51b47d5945e28cc3568a308f8f0c0479d47c3910621c426088528f7b27e44f4835f14611ae6415881b056221021e7c3cf0d721b3435d8a368d7328bc35c8a328f7707d475e46d1803204e2365c6cb0da22fb2363cfa123ca3cc235fc84f0d7e30a43668be28d7f1b1c36286bf17c11a463f08ad715b60d7c56c4191a49606449bf89fa82432674090899a86eb2de43488b6e82ef05dc1ba47b7940a280c3568a0682ef201c0bb8c290d662f821bac3751d791ed699b924a86db03043da436186da0d848aa436d93960db44ef43cf93f227ec35a89fe86e3082c14a85b283eb4cbc0fa835f06e2272a1e5c3cf079616ca290c5211d791ed6825813a8a4305246a3437b8f5e2e0c2908bbb06c22f121bac7b506ea2ef41b68be286eb0dec1ba8bb88f6b2e045d0837117151ebe1e98bb71705))))) (q (q (q (ReplayFast.packedGroup 6 0x3a42005c00b056a044a005c01b1f06002c83a9239085e114c0a9815f1e8a03840678e9101220ef43ab8f53046241b4180835103e9002e002801b1a1633f463e8ce502ca132c0054113803600146844073803600142cb8d6b198235bc0f888be800b13ac03980050226188412040058252044c80087190f8201cc0028061115a4d0c73241298226400438c87c100e6001403086211c764d0c8e68e3082270014083c01b00c2390203ac049012a11348c080d92362041a039c113000b11e4094828503f6400438e888f000a01cc135810d1ad2470c12c4073800a07ec800871d111e043403982850252470c453400583fa07ec800871b0e1e01d4002871d111e1c643a182852386472411f8eb883fb07ec800871b0e1e01d400287190e8604340398129047e39f20fdc28502520434029801b08f235a40fd8e070ed607f41358e6e850b04a4086801b0b2e028c6b585030502400438c871b0e861c3c03a807b000a0a644e189c11e2e11ec157859e84b3137c3b58e0e83fb11e42cb80a30ed609144b590b883f7006c0948e9703f6043423c850300be381c8178e910296421c74941fb8252014c00d82911cdd04a6086812903f607f40398241813e02ea0fec12903f6006c26f825883f704a408681fd200201cc38e888f238602ec63382f91af904a609481fb050a400438d870f00ea0014086807b0e3a223c38c874304810a1600d91c904b33a440a590871d4104ee0a980c102761dcc93f41fb825204340fd90010e321c6c38e87430e1e223c03a807b000a09062f28f1683f7006c421801b0296421c73881fb1d4508a600d8868825307f48008d9f0e321c6c3a1870f025201d20fec01b1ae1048e82591708037004c091801b03fa39fc6c2420d899e13448ca9106824708348218122841b048c0e285d9041a097c6338558841b11e400d81fd00a622e405d41fd802607f400d805300c211e422e8d4c83fb048c82181128247004c09141fb8cea052c281803700ea1c34446825907da1392091c01b022639fc0918d8483ef18349428319060e0472091c1230b2e12240fb801a83d342147ed41239b3e006c02982910175017e0a388788037017c11c8ccb0146017c150821f0b2e0104114801b0bb2097c16982cd077e4d3c14f8317041a466a00dc05f045207a411c801b083e0eb40fd8d41024635f20fdc05f003608e40f48d9f0a06126462787a50f421c143be8423000a0a1476641e980be08e4089c0611aa503b662782511d8e1e9202fc0130036332c20f805f247e20f405d405f893202ec6cf88bb084d006e08982391b0a044c11c8ccb044607140518239009601841149249247210bc22983631e0a02445f8801b0a4e017c06b80dd03d2096c07681fb062617c41a792b883f7423c82590ba8227004c6c280130226332a0d8c14702ca40d494841138026165c0f885470e2e363a076c479036102b61a581652069018608981890146018405681fd013e03b40fd82411fd23612120c4e71ad507ee0c480a3022607f404f80ed015a01c403088531b0502b60308113031211e405181fd013e03b40568cc5199233042098499099213dc2aa81fb0e9a43ec3c78cd10e0a21ac661836b048102b60fe8113013e012c0c480a301da165c41f811502e6365c05682f10b36056c29587de815b155426484791b0a104c24c879321f61e247f087f680c30624051806100a607f411c80ed1b0a104c87787790efa3bec2ab84790aaa0a143c980ad098e132c0b1857e80c3044c051859703fa08e40308cca83fb0624051815903f9018612f85d90452465c16683ef20c2018414f411382b22084089884f199a139c6cc483f80821182089c84f1b32028c08980411042107c2cb84611b22323441f485399923fa46b7484f9042213c2a88479090a13246cb484f9042028c08980410aa2104c23c859708c2365c26487930f123f846c7465d8cba1a1c312862310b520860ac882088c311440319357235e46f4230808a9043062405180ed1b09206e04a885c8e6b025c39a468585f21a1240cc07111451fa60aa87e8801711e40054807809e206a277c41509dd040e0a981028e0711bc87041f38bf607ca30ccf2d1195170e15088528b43119c80442238bde088a2b9c5cb0c3113a618184e88a8b133c8bf453d9016201a0bbc6fb02ed036e23780da8207026408140d18be603420f9c5f103e5117622e90ee890b104c381877921de332a1d5c3230d0d088e2f385ed0bd22732110d2231dde0dca076c1fd044603b42268d8f04422312111c2210b2e088c2448d6d1b2236342dd8551099213dc1d5916312c10eae229842f022a125c70185c3103235ea111cd9f086e088c1d584531032008444842239ae2105423c8d97099215cc6be42218b2e0714242825f2082176411188870abe3c8c284902b262e1514110829f06261562242c4850b2e12241d5448588a622ba202c5090bb6101209ec4d102790aa620984790aa223420fecd530227044c0fe8d71090a35c41408d85093202ec01d80251b2e132427b88211b3e363c9ab91af08a24914250853d055216e443685a0890b02ec3108cca83fb044c0fe4107820e2182154c5d5263507f605d81fd1186332a0fec0bb08f235c4140859708a635c442781fd0a12368c2de82a91b2d07f624285d503fa0a644e1484f83e210bc90880432472) (q (ReplayFast.packedGroup 6 0x154c42c8d0680c7004c0018d9f012200fc24c80630b2907de23b885480c7107c924845126ae018c968841117e63d5c04541079b1a1e6c6ca409180261372014c4770992154c24240038052041c00180911d2906c68a0801b2489017e2298481003639ea001c10700523a542818f83191e00140018ead1a160434751816b08ee132421d805f1d3a383400782228007140c00280031a1a3a940b584c9129a10ec25080d91d3d000e0fb91c91d2206c40868002836319d40a58d0703624894226848c80074724748814b0a06421c0018c7d1c1107de7c18c8f044607dc0d8422380920974226880b230220a4314901711be1cf428781530a7a1ffc22241f79d4202ec8718e9a83e7043400141e98646201a0d8cd0706de3412083cd710053041c014418d8ac6158437441078026041c6c2415f86de49146c04107800a483c6d040298026041c6c38ccd18d200146d28d99210e0dbc0a58d9100523ae2083c0131b0a004c0af81c5031a33240d8879d0ec2330c05380298052041a053d163198e129405341b182d6140c3ca8703198e1134865418d8a06057c0e2810d036206340fb802903d211dc1b7805f1a7907a66c68d3f08e6017a014c22304b601342e9844d1d0e202c23e84310936142c29388030cf60ff436e857722723d54333919f0052237a0d8c50302be174c0e2818d036234e48438eb7032634fa0d8c223001e06c475b836f1af506c60608099021a140c0a590871b1a318c23981e902c606c423385630ac205049c6834f062212ba0d8c2fb087a131c3ce8462831b041c2ca415f802604a60028da08227140c0028d9b199e05ac264894d0876128406c8d92820f1134743804d0891018623f801b8b9e142a007c223089a3a1c0f9880b0936200a004c15504ed0016004806108f2165c08382810226006c26f800520ea46940638153013e09146fd84cb015a04a4209800f0f9638c2094c09f0146391472686591c6606e43f083ba8037044c08382810012006c0308479000a41d48d2815302be09146fd827109960ad409484130932003c75c85511fbe402a094c2c71ca50016004800500c233e2063d075008a0254063411380c200246a941078012041a012c5d50905002611f8025031a011400484790b2e140c24c81b1050204a412090750286027c08984611c0214e470d42418012126428181b1025208fc012818d09be001467387a319d106c60c6801b047e140c0048499004a137c748814b082611e42aa81b121f6382211fc025031a002420f80610453028c0fdc76b02a6137c83a813b8182054c022810310a245ac923813a831b07ec0048503093204a46a08025031a00240fd841300c2028c0aa92f7047e090400484130aaa08a2120c47918c61a146b082470f964cf43c6423f803600240fd84130aaa214c114c4791fd61ea20c6c1fb0452365c28188b50f4609040c68d7a84530024002801b19861e8c42941fb8452006c6b7855504b1044e0b5922b215602aa012c113004a0a140048503093204a40fd823f03fa472475c87a31c4508fe0fd8113003641d48d2815f04e107f60a9907483f707f41424113804a0a140048503093204a46a1811303f60094004841f00c2028c060823f1d720bc43c8815524d646d49429137099e2adc97b932b06421814088862506360d249038765074508fe01282850f463662089c0a30b2e006c089828483f700940028ccc804b07ec0048285000a126414880250ea608fc83a815f1d6d08fe67f91c91d6d07ee004855108f2140c24c81b11a820024142829103f600fc20f801b047e055414f879105e2131c416883726ae363214fc2810b2e028c039423f847e0a12148c4c9071907ee0048551000a11e42818499036232f4142800503f6002424c80250146018414887e9098e0e346644291800a32fa142c01b00120a1414880051a1641d41d681531c190a46142829102860024002801b20ea341c264849902960aa474891c119f90a46004849908f2006c0048551008a104c0028597052241d40a9846111990a4687d8d06850b08a400d8d730aa235bc12cc0090826006c23c816b08ca41640c68d6c8453001400d8cc08017180480b4009801600241148259000a006c030828484b3137c140801b0b2e028c03a825908a6482212cc503000a09643d18241094a3442142c4df0502165c051828520ea054c14c87e102fe25c2142cd0f0f46345a12cc0051a4508a6004800b04523612120c47902d61ecc3d44229800a08a41b18cca8453165c11481f101760e046c74229800a332a004c00b000a11e400482290482346c83a814302a6057c70b8eb902ca132c2818724848308a4004800b000a1d4c68c907502be3aba114c0090016001411491c9056a090475c87a31a49090615a8753239200146894229845200260058d8503fa48e428e80091b3d08fe140801b0b2e028c14c82750b8626820fec5030502001400d859701460a644e181fd138a16ec69441fd88f627020fdc753198504a60b2929121563a0a089c28100e5002623c85bb001101ce14c87db068d002e002801b00e6002c26f8e910226340c8d2907504d6054c7378e0705ca0d143a38727234d044e08980ada34a48e422993848123469491c842f08a63d1404881dd10d1002e0398005003611e4281800b1a063a5c83a85510286054c0af8e07015a) (ReplayFast.packedGroup 6 0x4e24001815f09be003c0b581be83e30dc437c41e38b5e16c436986dd041208140618032837f156c04a82fb0e7a172c04d915904d641a42958657223105ae001815f0a16003c2ad809505f601142e5809f1e021b7c2c686d70cf2082c2d780c3076a1104019415f80064e24001815f009a1bfc051800f02fe002c2ad85cb18360184460850b10260bec143873d22b21a6c36d91030c0a25fc4bb848f096625e20afc2a902bd059631590cf12c60c142ff84ab17f9057e051800f02fe230469c816112a1002e00185cb001e002c7d5809f2712491404dc55b012a0bec2e5873d0dbe142c1519158805747fc876400b8006172c2ad829f0016026c91c845306c610bc90784f1093600ac4b786d7027709bc88c409b8006028c007817f053e34e40b0800b0ab6172c09d803f26f2306c120816510c60bec39e91590d361a7426980c30916482c075809b1f7a0d6c2c6413ba6ae11441f3813b095621bc37341578b96156c78e839d0b1905162e5855b00f61ca413491188207001470c8e7f19dd036668682671a2902ae311850f0a6d029e0f182fa813719e42e5855b0e7a134c247935722b21b5c9c4408f859e0b4c146935a80f725bc31c911680e7172c2ad83a90e52163202fc4570f7500ae2178453241e023c9ab400f8006003c04d8073009200ac0a990730e7e41d4002805f0156203406c810d000a029c03d80370e22051473c40d9800a34841b78d2681570014752836f1d3d01ce039809a814f014c002889b1ed23a9477e8e848137003c094405f809a1134743880b01b210c424d812710bd00460f88010801f000c051805f06ae003c04d80490c4e018e2ad809905f613442e580c102a61dc4031409b801e01ce1148002801f000c2ad807300be052c00780a70a06172c60d8cc918c21a8c2c6866b0136363421e870b0f3a0bf427280352029029e0019087014e026e2268f00801f319400740738006156c04c82fb098e017c0018d970296140c0b59087013601cc662409b8296172c0af816b0a0601ce629879d08ee172c77d8795015613cc13d869321d9017e001855b01320bec26885cb0146030402f84df03f601140a987710c4e018e93f83cb02ad017e001855b01320bec26784d10b96306c0518063009a01cc780844d050e1a8c2c6805f1d6e1a0c005405f898e434c6bd8cc700be1a0c11188b31ad901ce00792f702aa325a031c281014601cc0318eb680e7000c2e5836f00e649146bd40738146018e12c859480bf156c2e58c1b0b4a098c9a685a12232188c861400f8ab6172c60d86a32471002e2859388800701cc005800300be026c03183d5000a028c0bf800f037e140c4bd89730a161bb433a898080c700147098eb90a06018c0f98d1480c7132c00280c700c63ad204dc073008a054c04d81fd00060a741ea800b000a028c2818103098e0abc69682231dbd0abe002882508c6349c24887a6853b017c0018eb910723ada0fec1fd00e50a1605182991c3225ac44f42678542028c14c83d519de09f444f4223821a13fc0b592272106065a0dfc0051d7238b41638ede80e7017c0058003000a36946bf88251b35018e239805b2021017e002800b00be003c051817f00060a84051829904fa25c202fc1551e86018c942800b00be000a031c0a30016000c150806322d6113c14e924704fa00144b8816b1b35018e00580631eae4d5c00840638016000c935805f8542028c13e8072802300140318d9a801f05940b58e24801b12640e5400b80060ae40058011001e003402f8c7d021a0b94768826708e635a20a2c88f2385017e030800d8016003c02f82b91d6e00448e5800c80bf39fc762400d9d860b9c8ba8e210e1a0514006400f80220114005810d00e20ae400184ff02d6213491390870e361c740a18789111e496490d819707aa3abc7598223001e3922008c2af0022002c73f8d828023002c001810d057213fc0b5884d244e1c6c38e8789111e486c0cb83d51af201846bd400b8572000c0088285059a017c00582f91d6e349467f8257037d0be60088285059a002c02f82b900060dbc68888251a3d002e743825d0016088a008c2b90006004475c828500be349462184ff02d61efc1b78ced001e347a142c2b900223ae400182cd05f2349468d91cb09fe05ac3df828485f30ae475c800320ea054c00d845104ce0b1c1d68ec4859b004466682cd1b220dbc6cc42cd85723ae400184510a0636640b590cb0e5a4682008c2b900060b3417c91cb04960042163c165108d0046691827d02d611dc05587190e86431c008827d0aa60b1c67542f9a0ea054c172c50310723adc0c98e20859b000c41c8d968447025411141bf8aa609f40df901d1a3a1c140b584770e3d0b1e23b84cd12be424215cd1cd05520abe030859485530a7c14040a7814e332214fc05f0b2a028c12c817f11820ae2148d0d51b090966060815525ee44dc12c401b88fe006c24042859c462134676428189ba3612133ce2306de387a12cc03f235e4d5c31d8543094e12ac18d84cf2175090669f836f1a7908fe446867508da196a0ccc97d12da0acc4b9413b807e0444956862d17ed018690c844d00c102461ea819880c70dbc6c940038006018c6b88091075a41d40a98e0a8123000c73f80631ae2342c0228e7f083e028c1d68ce502a6026c0488cfd04ce04ea048c7490ef2))) (q (q (ReplayFast.packedGroup 6 0xac9328f79027500ae001800b002205340ad81a9033e06ac00f85090b9614ac015858b1ef2195c19186b9079e3aaa015c00b000600440a685cb02b61b1c292852b0352067c0d5801f1e0214242ad911903ca075c0ee802b1266073417d402b8682012c60d80a321ba4acc0748455004e02fc40e81cb06361a7c02f401f9e0214242e582a100e6087c22a802b24ca4d7436f8f7921124464013801f002e0594074402b9e02172c2ad8c1b0a56149412f8b7d0cae0b4c04785af1dd202fc03581088023002c00185090b96156c0088931035a014c0158f1d0b1a22ac1c98ee501cd00ae2e5855b1262306c015926526ba05f410585af0a1e07c2029c5cb0ab6014c78e858d057a03cc32940539e0201cc22a81ad0a1200ac029926502f90326312875e8023002c2e5855b0146000c008858d021e142406481af07961d747da86528193002c2e5855b0146000c008858d021e142408a80c90466051488b83cd054e35c20a2c0030016043c08a80c90346028c00880030016172c2ad858d1e3a194c8fa82030a120f3c1198eab033238ac0b78edc8193002c7808003022a11540d185cb0ab6028c008858d1e3a043c284804b04d23e2c3b187ff0da63d2422081e301923b94075814505ee195a0a2c04b01d600740fb88748057172c025852b0fbe0bc40f291191ef22a4482d83228023043c28485cb0ab6306c780814508aa05cc0d783cb002249949ae8915041616bc2a081f08023172c2ad83cb0a12306c025852b26f21f7c0f281d92232004488b802b030d05ce780814508aa043c28485cb0ab6068c0b9926526ba07cc1c2834d04063e2436f8541211214dc01380170fc907ce2e5855b0ca6082c2d78541015614dc88c862b23f60e8c137417383463c040a28455021e14242e5855b1836012c868852b26f20db40f9838502e6195c88c8fb303ca075c41688731fae1a7c0e5864b1d56148426d41f380964de40d190d10b96156c60d852b06da3c042848653041616bc21f91fb02e607cc7bc832303ee2a4443a41f7879e14820f9c5cb2232115c0f28ebd0a421a420b9c26926c1051628485cb0ab648c408a8729028a25bc31c807b035e05cc48a80f10c96148454887c2821f14242e5855b243e01cc22a810f035e07cc78e858d206e098c0fb88d70cc6039a0fbcf7103f2381419141f3a43e01cc22a850900a624543ae8b7d24c9043e150821f0b96156c60d810f022e0a242d882cf05a2150c12f914680a70a8410f85090b96156c60d8653041616bc1468fd70a8207c4548862926ba18145be80531f1507c6256861f01cd01ce28485cb0ab6306c918832500e50736325880480e7172c2ad80730e523c7413181cc83c702641918f710ee21b420e6c68b22b2259c88b41cb98360bec40e86d3088200cc19387e68017000c0ac800a82d7488c777917882274b6c16582fa820712644ba4077932a266c25e84b7098626444c99257127101862f68c408017367c6cb806108ee132403b800b22c640446b8400b80ee002c0309239085e147424b92111ae2040c12586148207114c0018893208e365203bc061000648c4665928d1ae101866cb800b241e4a7c8b1855301b6363a02dcf4f1f7d014e1fd825b0e66023a005c00b1b0900a66c892e91b31002e6cf800b00e200a46cb400b8016367c54384210ef2365c20981f6801f19bc280895c8017332c001923102e6363c6a08c8d1b2d00160ad9134800700140018e670006028c007805b00c2156c2e5800b2086189c05d8cf91906390401b821500a6036403b8e5881b3156c2e58c1b089a097423e86a300d901860018e650006018406c8e590476000c00580131c810366001805b001633e402982391c82258472f406180c2003a052cb8f14be12ec5c8405b801e3eac007920f001621a400782b50015003e0018e510016029404a855b05f6131c081811300b6003c90980ba80b7000c005805b19f1029606c800b00b605ac00180a51c7633ec9098e42814b1264001800503c643bc3c086a50e7202940e580ba814b00e42a98e2f0a3e06e4164824f0c2e3c7c2b880a50399078e67881cb19e505ae06c800b00b605ac0018cfb1c8643bc3bc8efb0fde11dc730416b81b2002c02d85530932104c001816b007243bc3c087790f061c1477d873b012638fc603827d045a431c7e58211150a06dc1a18163251649fc6fc416b8aa6104c6798cf704fa08b423b84c90e76402a02dc00320ea06c40a18e5900b627dc72f41138b96156c135907320d244640a1851d0cd60b8a081c0950ab60bec2e582391e46099478e85cd015616bc7c486d71f350366009800a814b085c33785c7117a1f5a008c099041a0fa2007c0031c81002e6a98003800a000c007800b014a00440818e290a0607cc82184df000a0362081c011014a002c0894011814a000c05680a500160042052c00b001e000c00280a303c6040c0b584df0026036473f8eb11d32140c1ea896b0149078e005800f000605ac8a484df000a078c74c8eb107aa0a120f1c005075a38a20b5c00f001600146c48005075a35120afc15702c1002e0058003001e028c0af816b037f4e24036c55b012a0bec2e58c1b0e7a004c022806d050e456436e80c30866078c07a8f4a80db156c2e5850b0dfe025417d8013089a3a1c036849b09a61b7433c90ed052a1f1c0f8416b8006) (ReplayFast.packedGroup 6 0x3adc03684c9013e156c15080d904660df440b8ebb011e02ea06cc55b000646942be80fa80db0894748405ba2221aa41e680b68057000c04a809f05f600ac2f685ff099e01b475f80d90906016c29b858d1f16195c7ae888322b1016e001809505f600ac267806d1d7e0364240848f00b6042422a41259ec203a2084c069109103667488eb7013e17542e580a381463af2063c37509ae1d6a051c0bb035e3aea03ac5c100ca0604195406d80064ddc91a80150cd20c5403a85d900d901d69bb826d09061644341850a80db172c2e0405b8006200483a914900ba238c084812f112d00ae04a82fb2396134a003c5490b41000e003800309be004c0ac802b1d6e0834104805b040601b405181fc80db000c00381590056016c10182090026083426f8eb70572189c0e680d90c82088a02dcfab00b5001e0ec81f680070764063806d0452410c26f8159013e096403a82a9049e0774157814b0c82001c15b800320e901b6063806d00260494113818900560a9c26f8723047504960c4802b1f5606fa036c55b012a0bec063801302b200ac14081cb04fa027c7d582f901b201b41198285042a13dc0fc85690379031e0ec817f09be0564154824f029607c415b80c720ea0abc092800282ff05fc27b8159083e00ac02d82850072137c1168e47188d05fe20f84fb03f607c426f81890ab6025417d85cb002600ac0bf805b056a0b5414683d5053e0a34363834516522c9c235837080b706c402d41fb8312137c01582c683e3132486f41d9802646a40ac826b03b207ec0f181f108a602ec8e887450efa4bd40f241f183f6165c14c826d090217542c4840d07b209040f8867104fe2eaa0fdc1d90b2e031c0fd826d048a0a8c74841d98b2e0a64135826d0622076414a8289050e0f5413f89bf0f324b944c34311862204ea151d1cb05560a8a188c311042a07ca188c27f0b2e0a641358233130d0bf60a585030c5d0be60ac81d881eb0c8c37d866101e90bde948879f16950b9e31283aa85cb17b495e42e38b96442a16bc31726e1026e125809a859b17441478fe3016e4334032817b0de50b2e2a9859d0996422a164c649126d000e001841c858f000c20d40a9800602a215cc00318e90ade0018ce0856b000c66c42af800637aa154c0031bc10a9e0018dae8547000c6d5429f8006334a14ec0031b610a560018dc6851b000c66d428980063722143c00319ad0a160018cd48503000c6db427d800636ea133c0031a65097e0018cba84b3000c6ed424f80063712120c0031bbd08ee0018ddc845b000c6dc42298006379a113c0031ba5088e0018de8841b000c6eb4209800636fa101c00319b907f60018de283f7000c6ea41f9800636f20fbc0031bdd07ce0018cde83e3000c6f841e5800637920f1c0031b8107760018dce83b3000c6da41cd8006372a0e5c00318e106be23a85bd1029061e0c38a63173e13045c94187830e298425d8b98830f12d42598a6882e727c44fd84b313e505be0ab816594122874260894282af055c50984bb1281055e25a84b312950516010801501c504ee0018dd8825313a489d8fb902f2142c1139054824712943c5905c821f11ec5fd40fb81f6120a084c81f00ba41d401e819b0c22022207dcf4300ba207c471819f217e472c33440f58cbe0bea06fc3a1074a037c0668032818b132c8568504804f0b7c01380c52096178a079c69b22b1026604c812281df000c6f640e58e960b4474840b982e202e47fb814d07f6215c0d740ab899a13ba051d1c311d643ba04dc27f0b761a943a887051e1a0adc78b851d10cd023e23a87ca80e71d548e8406f80d244743fa873d09b2279a035c5bb26861d3c965406387ba0f5433b405b813e026c9c44053905e35c2015c4df008a1dac1358062802f172c78e8f79223100460559118801715ac500400380060564094800302b2002c029800b2712002c780800b0022028c001806b00de005c28485cb0ab6113403d84350c4a016c0ab802a80b7195c039402b8006002c2ad85cb00d6142400880a300de1134229805b005601ec78e91e3107606242b983990466235c0d188271082211441588130db20edc1f2406f80de3c0202fc5cb0ab6017a037c5090b96156c82b85a1089a01ec03781570d1645642a4830f222d01be2ad85cb0a12415c226807b1e3a168428b84530646023c8158fbb0856030c1cc86d501ea038c07d806e811f14242e5844d0ab601ec495405b8a12172c226855b00f63c74229907b00b6098c88b80738d164562035c00b2712002c780807300d6002c00185090ab600442e5858d22321134229842912de18e47d9834d0bf612a404781ab0399023e00b8027000621d407780eb01ca228436c407380d60264013800b0006142427a80110b96156c2c69119253e487c13184290d4206ac3258d951b3a0b5c6a3406b8016156c2e58011000614242c6921900bf25bc31c80f08023000c0ac801080a7014c00140118016000c0088053a712172c2ad85090f7100ae07983708023002c0089388803f3d241f940118016172c2ad80030a1200440a6815b035206ac00f8f1d0b1a3e2c77280a7004e005c074802b0eee1b646b8402b803e002c2ad8003002205342e5858d0a12056c7c580a7035601cc81b86c700b6445c1e7840b104d007e00180110356067c0d4815b029a002c28485cb003e)) (q (ReplayFast.packedGroup 6 0x120c28580b90476179c299420f812e119c28881410cca15920eec00302e2089207bc00302f6176479181dd02f205c407b820f0a1509060978229073d03de001809703ba05c490b8f2309ea176428c84e9010a03dc22a927b04b2069c263812f09b204d4838844b207a14ec2c680330cd600d412f8241029621dc6bc425f90ee353212cc003242e02140bd80f708aa49ec0ee81710a3213a423390d908960f9c18e801302860906001808500da0904127c4991b0909066a98d850d2e365a07bc003012e07740b882a1043e025407b86ff093609049b7905718ce419a120c00303ba1bdc04a81631e4613d422384c7000602140368d970876363a07bc0c10006077437b90a109d20a8410f8171242e021449580970a8a4104216851310be14a407b41dd800605ec90b8f230bb21464274808505421fd4059854b0042005401190b50482061409c814108aa087c0ee89a50dfe09642968933049d09660a084670a36319c98e424f812e1bfc21a90af01ef0c1c7b080f701d1077600184d108ce1ee428581ab03ba10d48578f79049a32da120c00304c602cc032817b1e461764274820f04820fd47b2824f0a150906001817b0bb202cc032820f04c63c8c12085910abe07cc2854241800605ec2ec80b300ca083c791808504c60084274825905a6451c1204259870620ca127c00303e6221c104420f80061464042820f23f2175c34183fd027e4d6a120d3350a1505ee001828b02f602da11fc52d046506be001828f035d079623d81e5235a12c450941e5896612dc50541e3896229620edc00309d23d942b285f30c021f420c9c949127a0acc49c414784460e8209dc6cd158103be4aa8688812f025c00140a988de12943c28795094610e2001c0a90006099a056c45100d902a6077826702b2078c1338013027602b40c9826704aa079422f90e5015241d4036409182960242056c19304ce0564009813b03c609542818241053a051c80180a9047e1cbc8e1806d015a48342dc81da848331f4133419384ce05640f180bb0a064724120819323960a72126c4570c9603c211dc15b07f6096c178936124ea101432e41bf9d1e0c7c797414d837e4dec0b8814d090e44b20a8c17102a107ee26481fa81e71cf40798fba845b09143f187da84530f1c09b8180844f17a49b1400980120512112c50b0905088e3328354818b11c406241f5851e02dc8dc85d3012e224c17981f50b65083e274868304c616941fe85d724f2157c11a833d1ffd082693d8480837f05c405b8df525321bc2036c06d1995069e04b82fa830b20440bd83c5016d01b60df820900da004c68580c3013e02541ab8cfd1a3209340ac91cb19f210640c28ce480db06fc0098159239a472c0228cf900da10646728f29048a05fc0d38192841306fc00982b4837f0564107809f041206fc04a8d19018633e49c391cb19c609240c2420f82b234a467c91cd2396140c67581931a2508362528942841308240e181bc841305640618253270e33e404a8d19018606fc0c291cb19d5080e19a8d5b06f507f65a788650d1d07ee27b913e83f3011c11c81f7812e20d20fac4e92246174c14785630ac20d342a485b483e7119c89d8171004202dc0a083c526cd07c60d893731e3907762338171016e120421486f10b1e47d42c640078b96269405a9219000d0766891912d016a072e1fb815b1fae072c28481b4839b46e492741cb87ee056c7eb82eb266a039c0a28a911e5e2dfc8f441c5862a01942e041bf8006097a0ded1cd008a004c9c741b18b920d4a0d7c5d305a105fe1a282ca82d7224c0279123012e03c405a816b256a319c896416b846e071414785d30ff5049601187f1081208dc6bb838b211903966cb91311b1d02b628e923903e5025663e80ad22f2025424d80e50ab6172c053858c81cb0124001809d015a45e4070849b0dfe05640618357012a044c37b9043011e008c033854b00ea157418983090782181419181f4815b039400191cb02b2025479b858120ae161c24084831266012429480ad013e410c06183570a16023c0b5802100ce02dc03a910506020492072c0c306ae025402480032396044c0ac8f370b0e12042c09057090624cc2c586f7208602b404f8233016a25bc31c851308d63e6c38486db01ca05fa091c46f024505fe7058ea10d323a6a072c0e502e60acc3de40e58a6a262c1af899c8187028c02492350146012400190431d22027c10780ad04660df40728ebd0baa3d7424184811d6e11640bf855b06a602d40d781b1037a1a6c36b85c90852144c0df84d30186125405781991c96059c70841bf98fa028a0ded15918fa1cf20d8c55b0ee906be3ac85b282ff028c05680e51d7a000c2ea8f5d013e410c1be82331d2205ac33980b70e9631f41b3416b800617547ae80ad00923cdc04e809f2086025407d8df501660a5c9768021060245ac1e68c7d0dfe3d8479d80e90df2126c2c180a681f742fc05786690b8204ac102803281cb1aac0518f37013e410c04a823306fa3adc07285cb0b12161c31f91791e72488c23d84f706e9039604f80a30092410c1be82330d56027404a84831f3a03940b583cf01b30f3407840a38ace0254015855f01f63adc04f832301b2164c2c682651112172c0518e9081b3036401540fb8abe09b433e859301b3027c932408f912e3cba015c4df0056) (ReplayFast.packedGroup 6 0x5ec0d78d5b00063f8c07b8013001102be00180f7039a1bdc0578143200602146cf8d8f082a01b46d08d9708e2208a057c0030172176c24185090542087c0bc84e9010a01b4076810d015e321479f40af800602e42ed84830a1203b4042806d021a004c62580030026034c150821f02f205ec274831b015e042c00a802102aa44d2057c003039a034c01080b90bb60a8410f817901ee05ec0c2811f015e04e40a082d3099e134413b8fed07bd047e16882cf26b609da076c0ed02aa000c05c85db023e120c284808502f213a407b82a1043e0b240e040ed800602e42ed81cd09061424042817909d203dc150821f0dee152c08f81c10c92034c3558185027202dc167812b07a63cfc376850d14f217c42f98565034e04bc4738a41148a03b45234139800602e42ed84830a1202140bc8649002a008407b80af05820504268805b03fa04e20e0c003010a01b416983fd1e7e153464c8caf190a094449d413992ca1be208fc00301a601440e686f709d202e42ed84830a120a8410f817901ee05ec08f80b702c604e416881c106364d6c19e81c704c2400c40d812f0df2069c32f805a838f365c6c7821d1aa507060018085060e0dfc12d823482730ff479f8c99196632bc6428ca5207e32a2095c00302f202e42ed81cd0906142409480b70dee1164150821f0d5603dc2748a75147a04b40978a6f034e04ac79f85f10be61592095c22705420b445388a8d14ee12cc53980e107a229b2094c003010a153432482d0823f000c0698021039a1bdc274854b0172176c241850908b20a8410f86ab02f203dc0bd8085015e0af408f81290282133c268805b0256047406b801302aa0c1c1bc8276825704e45408a7d14fe292c0958a7a82730a8409c8a51149e293452486550766084a09cc9491286251c4a7812b89da166476d412980060e1c0c2411f8d5604e41e491f50df204fc18d833f147628fc5218a41148e29141d880ed8ca2084a069c003039a02e42ed84830a1213d407b8f2f04f6034c08f82390252081c0db81d71256125c6be8d9f01da354a094c003047202cc05c85db09060a8410f8c670251047e00180d3039a13a405c85db0542087c0bc80f7023e09dc10381c10be617ac2fc88b11e7e016c1698a8d0df1047e04b80030166400c024812f025600cc85881a681a7055400180b90bb60ff40e882d303b60e6479791f5039a120c372817b01a6105c13083570dee13a42a586ab023e0a841038513017636840ee81c7177e2d045e18bb51782447c3b49202838f0a9461881c716e907760ee859913ba0a945ed8c3305c22fba0eec9d5054a2f9c5e982e1185d076e00180b907fa02cc2ed81cd09061424150821f02f203dc0bd84e9027e0c6c0ee81a703b632820eec00302f21344114805b07460ccc37c41d1800602e41fe8f2f016607342ed84830a1205e407b82bb03a20e7c11481a703b746cc10341d1800602cc0bc80f702f613a4042832f03b608d40d3804f03a204d41f841cd800607340ee8069041a049c2fb844a841b000c0ee80f702f202e40e6911d0fea49bc03491830bb605ec2748f3f06360834225912b272e17ac2fc805b044a0cf46ad82bb0df2069c120868e844b000c11281dd00d21fd488e80f702f202e40e6820d08964e5c274926f1e7e05ec18d912b0bf20c842ed81a7025e016c2f5823b0d1e09846c2423b8df20ccc19f80e6844b004c00181dd00d21fd488e80f702f202e40e6820d08964e5c8c184e924de3cfc0bd831b207a44ac2fc83210bb60b4c11281a7026a14ec1f88035045204bc26384f501a209dc17583a30cd621da112c00300b6176c1b4889d0dfa0ccc19f839d01cd0836001817924de03dc10684ab087e17b42ff82090131083600184e922de015c9b284aa83bb004c00181dd039a02e42ed817901ee021403682250312192408e840305a209ec11d820d1b32360c94e82fd1ac2105c75b420d9912083211dcd9304763632112c1cd0172176c07b8f5d044907760098d9700060734009808500da07746c9820da5d236220eec00301ee02e40e681dd00260894042806d021a1164106823b8006021446c806c844b355c6a88d4f00060214036805924361e1c3bd82251b0e154406d422580060214877806c83bb000c0b88700839b000c05c85db010a073206fc4ff02e902e600180b9051e02dc0b885d3044902e60ee817b0d4e03dc10780df0172179c2f8868704be32a40018459010a01b411d825884bf000c0b880b7058618dc0c840b98006077403e817b01be116410786a701ee02140368177047602e412cc259021e396212cce6b0bc2397211dc1890a1613f411d936b1da908ee0018459183a004c6d041778026365a06fc003041e077403e817b0d4e05e407b84e9230649bc37b87f5223a0c6c16182bf02ee12ac28080de82ef000c937807d0bda17ec2ff85650131037e00180970a1601a4225912b272e14ec95185ff0bd60c840d383ab157608a419880df02ed083e0098da28413000c03490f90895043e34a84a5021e30720bcc00300ca05e405941dd8542087c00184830a161bc400181dd0166120c107801502f6142c104843501ee008411d84d116fe488c3b983fb049a32dc05c423b812e05043329366841f000c241850b0de2000c241850b041e17cc05c420f800603dc0ee80b30042083c0d3817b0ee6)))) (q (q (ReplayFast.packedGroup 6 0x5aa063c009003e4e2402487db000600c400f86f71126012491c800308b24e240638003012e00249c4912300da4774796888b23da06cc0b88223115209cc3f940c7801209cc5fc40a99aa6365c6c78503021a212a040c00906060c3c2074031812e000c024801f24720a0c9c486f712561274744849707560354040810b270241ac3da80311db9020604b8003001203549c4892b093a0eac744806d0152031c1088da30f6a05b420683c1081e0cb428380ef022e02048e987ea818f000c22c80030012368c3da80c70782103c19a84c309722db206ac09700060bcc06c80b6818f000c00487b5018e0f048df40a98006116405440d184e61f6c5fc40a99296251425b894280ab0c641898180809300240019003003e0a0c79b815923a6050c8bc849704ba120c91188090b72091404a923900da053c3da8edd006204348e68c7d1bf639b40bf8ebc806301b427b884b1dad007e00f81590006025c004801f200645e479c847b016a3cdc02480952472142c8e68271025207a40708c7d01ee00c4011908d0e421d9c3f682c50df21b7421940318006002463e9179016619a405c83190062496c06a8432803f000c095850b009a10c423d844d1256125c00f80e1028613d491c805506a6156c0af81b10292131c097866b01664234108806d01521ec43d084e4815335446a784e501521e7202ac003001204ac28586ab009a10c405a847b089a24ac00f80e101ae165c91c806d01a21bb4370844301ba05541fc839101ee08dc0f5915918ce01540c6810d1905037600482750276358c6cf40d180060024095850b009a10c405a892b089a11ec00f80e1247204e40a686371e0e1b9436d925b031a0c040d3915901e604c46cf80d1040209cc06e87f2829b000c04b9239009a10c405a8139089a24ac24e849b003e056c191868f02aa03dc05391030a9e05320adc003001248e4026843108f602d409c812b0a16007c49580e101ae04fc37c86dd0d3a440c0c680f7034e05540bc812f04ea0c6c05991251f8504e610f812901b904ae001809700120134218847b003e24ac070849d02b606ac8918893102203c47448139075609d446340dd915201b202ac00904e61f6c05d8a5314d2299453392e5042e015200fc92b003e142491c80dd009a4964633818c80ab182c02a40dd8006069c245801f0b9e3ddc60d85092472120405a9219085603cc0bc84d1093a49640608605025603440a480dd1b3d0526001800903e104ae00482331e92356c60040dd800600247bb80b5183610ac92c831b093a1aac2b3812b02921f347a480dd01a209cc3ed81670d1e0d5c4da82a51345059e00485670fb609cc6b141498012159c07182eb03fa09d409d8a6a825700242b3810b01c60bac0fe82750276358a00fc01f08f6413a00fc01f125503de001856101ed007e001801f0bf2158c0d385a10cc2082c37b854882530024095401f8006025c00481392472013424d849d0a1610c43229123089a02d4078814909a6088c17d854f029a233c16f82d905ba038c00f81ad025105360368ca90b8a32920a4c009000605348ab90488283025c1734139812e002400183530ab6122c8ab858d0a160534053412b85fe08dc95a412980122dfc13983a3118d047e78e85cb0ab60e4c2c6411780121dba072c00904e5032e0018009012e4114021805d1a5e48e4217831701163c4c0e980ca818b414c001406f822e0012032c0ab1d6d004e37b80028013004c001806f051e02dc0b18fe300a214640a091b900ca00246a18d911aaa21ec6cc406f802601940378d9e810b363469e8d4f02ce0312037c003012e485c79184f50bb213a4004808500da0a84072845500de087c6cd8d9318da351409c817500b2132c4d281292076058c0918da908021bfc744925f0c9e0652072c003001201a43fa911d023e112c08291850cd217b44d28645000600240828669134a13a4150821f1d1e498c20085d911323e2c1268da280df363c001808500da01642aa80db1b2d0196001806500de4c7c107801302821bdc004808500da36840728d4080df004c001808500da0194094806f1b0a00e4095866f1b2e093c27c4129910a000a037c0650ace1204094830500060504004808524f61154797806f023e08240d341298006159c03281410542087c2748009207617c42f985f509a604a20a0c1f50005037e6a982911a8103160628d3c80cb05dc001800900ca1fd40348669020a46e4773811f223903166a790d51b01019600180c500ca004c042806d035e154406f81410291037e001800900260214036817b1a7a037c6fd417b8006004c0628065035e1544042806d099a13bc0bd41af9aae13fc09c417b8026363a0a4c0091a8105060b385c51a9d019600184e900120a3c7f180b700ca15b209cc003001202140368d451aae4a3c6c940c58006176c0098009010a01b406286f70272351c6ac92e31b1504e60018013018a1bdc004808500da19bc6a083eb0c1e3612062c0130256174c0048d531b4235046c78551082a0312095c5db1b4504a62b281a6823f000c895851501ef1cf40d340ed829209440bf40d38cea154c1a2872b0f921e9c2ba83ed09c502e61829094815f1afc36280af0d921b045f440af8d8a2fac3678c368013000c05781790172176c2418509051e04a4150821f05360b342748f3f059e) (q (ReplayFast.packedGroup 6 0x35ba017c0091ad9007e034800280173acc70e84cb01a5001e01781590006002404b802f000e11fc28480d5003e272400280b508b2448c0058eef0086016c02680531b4614bc1d587b680b7002400180970466077c7d98f49046e14bc0528335075604ec06e822d266a02dc33291e6809b2d545ac8b53096612ec5a88a550282068c5ab8b230d5a13b476e401f8012002c017800708fe14242ee848080170024017800708fe142406a800509023bbc0218567047e161402d8b5516b22d5c3568da2800f0024017804300da0014005801f1ae6036c2918003000e0d4a00fc0090006025c002804300da002c02d802f089a11642148d9f1b1e14b411f8529134a007c05d805f006e03ca00fc01f08f6013202dc00900a614b46cf400b8012025c00280430016014c297856701963bbc06a8da300b6038423d83ab0fa9038600180cb000a3bbc2268459085203d424140cb801235c4001802f0a12120c4498005008601b4005844d1b1e1164214851d1b42365c252921b0f0e1f0478682ad01ea24144f9405b801216fc6b8400b80060024017844d08b200142148043021e002c01883e31e922e340b2402f9aa60024001802f09060014065852f01da10a42268f372006116402d80e10f9e3cec1818301239601d2070c0030012010c227916b18fa01d202dc003001220242e7822123a6053c3da8e68805f03b423d802f0006032c076844d000a14b422c800901c23902026cb6116d612d42598a5d16922dd2017cd530006025c076844d000a02d47a5845908f613d4065852d0a5e10a4021806d1e6e400c8e48245028631f428581e91bf600bc3498e5900b2016c265804c80b71334091404d9cc2034c75b402f800616d44b7829308ce4134017813f0df2457c467402f801200bc20382ff119d007e547861d1692013402d801f16b903b62408005019614b46a991c90b7231f46fd8e6501da392a065cd53012b02540de40438006017422980430196023207ac1e51432282425e8a1c8017000c00486f708b2001407a810b131e00c47aa8f49001624fa085c00300121bdc22c80050852043c0188f551e9208dc19a87cf02ae05cc23d82b1143503d600186f708b2001407a84290216043e4c98991096212d425989951272266c2848f2c821700240188fb31eaa3d240c340f58012263c7d989a881e3002475340db8012036c4d28ea681b7000c00486f701223a840048eab1d3613241dc409180123aa203bc0091d41013e0048e40803f12d45b44005800601dc7d6801f0dee0dcc9088497000a11ec27a923900da036c02780952392056404880e19cb2397c070853e81230434078884b1da6024475940f19db2024475b404f800601dc37b8373092e48e403680a9012e01dc7d6801f000a11ec02792390a12088431f80f1079e368a078c003001214240d283c1016637d409240db80123a8400180090dee3a6c03b8373092e001427a923900da212c0868e4102b235c203bc003001201dc37b80f11d4e002400f8ea90aa248e40368e9b00b2036c75040f1801202546b840778012000c91c806d25ca08cc37b807701e23964086893912563d146c740f18006025c00f86f71daa0014284863f1d9e203c76b4077a47201b405d8037003e01dc07880f39b4216ec2de8d9f1b4626946cb900f1aa503c6004806d25ca08cc04a917901e203840868f45127103c6004809502b9038673385bb1cc901de0048005247201b411992e5131e11ec40c4005801248e4036847f089a001431b87ed01c203bc972807681df002464840e180120dcc0279239000a1fb400f8c6720060384053400588fe007c241844d000a02542ea80d70baa368c00184591b42363c0878d9681af025c31f40d18006002406b404d809a296a02dc4bf09722d6a026c1e314ad00160268009003e031c23f9239000a120c2ee844d086a235402d82711e6e04ec068830110222fe4004813b04e201b48ee8f810dc622a43f940d1a4b62fe202dc0970006002400f80c708fe113421a88d5000a016c79785c1040a0c0c019925b019e027406840dd812e03ba02dc0030012025c033801f08fe0014063844d11aa016c1808297016e120c2ee83f9239a0bac13980dd0dc603be930814681bb0024068405b8012496c8e680d0800b007c027800500b60bc405340d98006025c0df40a7800600240f7908d0376170202dc003001200141b9804f08fe007c241844d106201f402d80c7014e027413a80d783da35dc2e040a78006029c74780e12119031e00180090389029e00180970636019c7ad80cf063d016e0018009000a007c181830107be1702002c009012e0dcc027801f0906177491c8f07006208dc19a800501ea00240018373003e120c2ee8b4f00b61bea018c00300ce07fc7974005800600243b38303067617040108005006101860048d70809304346a94031800600249428074803f025c00180092472007c02480312246224c05a938901e201841198f350c6a1fb47a48237009e0dcc549833502e206d40678223000a025c004833507c209d43da82031d7901860048003003e00c4241807d27120124063804f014e44b403082ed1a95029e0638319060e035a030c003012e031c0188893003e0884241807d2712448c89682e907ee42340a8931101663cbc111819b0b460e8c03080a681af000c01880492472) (ReplayFast.packedGroup 6 0xbc09580570942058c03a8413009e03c404880770aa211d482c4057805e0044084404d803201d401c841f009e01dc0fd814b0146018200cc057005e007c0b5812b00ea00e400c89a50906026427a804d0cd6040c03b4019805e007c0c68011003201d42098091012a03c403b8125213e1de202bc01900ea16e405e854f019e015c335857b026602542b780f080af00bc066805708f602f4233814d003e020c05f80130baa157c181808102e230e432687b4817f01d40668083019e00e409984250efe1e5c017801f0896128403a804f021a140c2624083805e04ac008801f019a112c08284ab0bf6444400c80bd00ae17b40b4847b230e033c03880a521ce17542be8645017e067404180fc819f006405d40bd805e04ac05e80cd8022076c01740bd803e0332032c5a3019d0046017814d04f6006400f80110256112c26c818700ea02ec94e80f0802301c400c802f014a04ac0b3821f0022019407280dd271202f41718149023e0e643a0850b03a2068c1a040bd80220064017806501ca02d400f801301ba05342d384810b5a1504038812b00ea107c29b858b126618ac30e80bd125e0e4407340bd8df2115c0b8404d934a06940264065805e05342d581510b4e12042a0801900ea107c0328537126618ac6e886de80cb0194171866b005e05342d58151098e169c24184f500ea00e443b4065803206f2008c02f029a169c2d58019002206f4032401180ea107c008858e80cb006403a841f082206c443e80f0803300bc00c812b017a4e24032802f003202f42419389003e05ac0a6801302a207040dd857d0af23f0205ec019005e04ac00f816b02ce01d420f80bd01da02d40c3850b031a04fc0d18243095902f60768019134a00bc0b3821f21a2061c2ad80d30cfe02f2076c02f0096074a05ec02f0032059c10f90d1030e156c17180d30a56412a04cc64d0e820c0c0b24019803202d4017801f02d60534095807100ea107c10f809908ce16ac2d184830896498c08283e7207212ac172804b05da482c074819f0ff21924882909b194207ca04cc02f0032033c095814d02ce007c03a841f043e054424184d9089616b404c8893027e06940b881d90c321a3422b4099803200bc0a6801f0256054426c844b0b5a2ff4067848300e2059c10f80d302f202f404c8137099e04d4097850b0c860bbc8e280ed0a9a3002076c21f0df219ec0bb80e106b9034e01780cf090613d40a884c701da01d401c80d281db00bc095801f039a03fc038910500ea107c025885081a701d40a1913e819f0534095801f0b4e033622584d902a102fe37d87b502e101361268170803300bc00c8165037604ac08484d9003e05ac0a681c100ea107c0a88227009a02ae02580d103de0bc4070401982ca0c0c095810909b2007c0b5814d0382031c0b38075083e471402381510262089c0668019009b1444298402f805e013406980451e5209148e68177239604941558090809b00bc0ac807100ea107c22a801a805f01d401792e90099025603a80bb0e9203c203ac00501d9019626c81088087058c0954013830e07d2003c5b91bf6392c0bf8e64800b004c0028007008601b403280d3024a18cc03b406598fa0184002c065008601b400292e5014a001c03a8013012a02ec8718d96812b01b40c48d7b021a0f5449c898d22d605ca03ac357008601b400292e5014a001c0c4807502da41ac08e898d067e0cc41ee899b054a262203ac007008601b400280a525ca4db2032c0050129002e0678032800b02ac79b824518fa4724002852d000e010c036800b1d72389c0a0872d2385002e055900302863cdc122801318fa47240028007008601b428e800b00ea38442a98064815700142968527000e010c036851d18ca367c633850300ea35f42ef8d410aa602ac743849705ee365a055c04300da363c0558d9680eb140c12b814b0cea470c32d872e8013008405f81cc8007002403a8002812f0024001809701f5023e004808f000504260048109000507de04b8664830b061400141f58012170400141cb8396000a0ecc1d9000507ce0048d4a83e349b400141ed83e6000a0f4c1f90005079622c80028227025c08941e38c0e000a0f0c7350005077e04b8009071d0776004906c83b70024985800283a7000c00481f683a344b400141cd8cd2000a0e3c00907b104ce0048132838b00241eb401d812e00720e0c009124106fe00485b6836b002443f41b3812e0fa20d8c0090fb506be00488aa835b0f0400141a7812e0f0a0cac097075d063689d8002830f0d4c001417b9bea000a0bbc0091d2105ce004889482e3002475540bd817a000a0b6d3810005015e02b800282d73a3c0014167a4de000a0b2c009229e000a0afd03b000505767dc800282b7025c1944157a4f6000a0a8c09722e1053e97e8002829b447400141478012474a0a0c45b000504fe8c980028277025c1934139812e0c8a098c097063d04ae3fa8002816b02d40014129812e0782033c067000504960048e0a8247002462a4117812e0bea087c009052d042e004840c81eb002420740f380121022076c0091d290386004827481bb002413740db801209e2069c0091d35032e0048230816f002411b40b3801208ba02ec05d0005029600482328067025c0194069816e000a02fc0b30005016e797800280a705c4001404d8012))) (q (q (ReplayFast.packedGroup 6 0x26c08d8245004601e4026cf1d00d607d2011c0bb0046091c04d402380c2026c08d8139002e09143558f290142030c00a80f707fe0d5c02d876d06c1005e04d80050016056400b801f8112357200bc6ab0136056400b824500460634029804d003e00840338069023607b491b810f0b9601ec78e40238d56026c0ac8017048a046c33e802300b6017c0b581f100de033c2c281b30906134c0d2849302b60e7a067c09b048a046c011805b02d63c74057c04b01d901be1cd819f09064e242c280ce80471aac04d8159002e091402e8023002a00848cf806f0261005e0058245000a1a344e381391ee23de400b81eb224a044204dc09b001600140ac8d848157000c070409b8156035c04d80f90d56142c06a81050201026e06b80ab0d56039c2858501020a026c07a89f481371aac28580af01361ed2082cf7f090503d600286ab038a071c00740e781ae039c055409b807e026a073c0f50d56142c00287d90202186c78a87dd1f1e0e741c4830501ce05140e68219093d02be02e80f102d602ba081c50b020304044ff89fd0d6227d2080c10114721b2451341018d661af451240d781561aac0a381ad0216011c00c81af07260ce419b80d7020200ac03e80108203002460040f984da000a06bc047066e0ce40da80050a161b2c0be40af8d56142c06b91e1069a16a42f48645015d02ae07a80ab137103d635580d481571a4c07a80ab136611ec4d440ab8d5e1ad435d80aa81ef0e5408540f5935e26e435b86bd0d6202ae4da89a723de26da053c0051b0902960018d52814704641d3409da5ca004204dcf2d1e6a015a047c1f5011e026610286d4812f03e4080406d80da03c204ac339008d01f6972812080db03ec326406b80ce01748928d77065e01c2022d1cb008a078201ec05b00be00f404e8f29012e03fc0c3812f0399019607c8114808f06b407a4019835a0062015c03f00ad002e00589a501aa01ac02e818d0166079402380651b4201846c78d971b46129401585bd022501ae0c48159001d002e001800b1b3d019602e805f02d603c401e81250139011e2ad85cb01ee4562005c00b0ace000c030400b8312159c0058003001e01740b58041008e006c05180570062319c0af400b8176159c001800b0932109c3bf8f2724561de43ca806d0ace0624007805d00be1bbc00d800500ba00fc051802b02d6015c0568031019602643fb400b8932006c035851f04aa109c3c086a520423b74284806500ba03c401f80a30056015c05682110062032c0ee92bf03ca0c1c19e8609036e002c3e740658ace0624032406d8312053c0c6800f00b901ae0ac8d6080cb000c007402b807e028c036400f8022354c0078d97005626943e98da2805715542cb80390236367c2dd806b0e29003e0078da1003e06340b5812b02ce019401c8005005626942ad818727121d0426384f5034a21dc89f866b0b1a494c04a86df04d21482015c0391b2e07ec00d800503b23112007c00500564ba4877849902521b0c3c0877f1e021a94793800f1fce3b72015cd93000a43bc24c86c30efe3c047938d911fce041a007cd990496003a00dc0a7014a026c0028add00fa17f42f782ff0156120c00d802b020614240d481271f2205ba081c2ff061a04044a0810d1891006e16d89e305b227441ac836513e228540d586ed003502ae00180a70136050c055803903f63182055c00518b5029605280a780ba00fc09d40a5800a2b7417f830d05b20b7c053810101d2011405240a782b20014052c49918b5026e0028add06160bfc16c809b02b24de40738015009600fc02f80a50342316c24c821f00fa284408189908137001456e82ff061a0b6416f80e701d6040401f406b8ace000c0998d8f00b204146a98da125a2147401c801100d635f402582f1014e026c05541338ace000c968851d02ca00c405341058ace04149684131806201c2082c00302620174078804102d60704082413191023682094cd9b25d2364a082c0a300ad033e0e081ea808f010406780bc80370bfc18480f4800f38d471992e91c6d000e0de81590252000c7a391c5008e001400d81570d86017c02d815300120734019801d020a03e401791770b562a447dd8150800704a400281e90d86120406391c5028647240ac811b02a607340338003060204048c4800682533d1c023805d00be03fc0b5815923960602092c1c10336015a08fc039227d047605f80bd817a015a08dc2452352046a06cc05d017e036208dc0610496367a08cc1f703e1045619f810081ff0c1407f80f9034e015c0e781de82271a5460e847b183d044601881f480cb01940a6410982f202d418d4103856627c207ec0050d8502ae3899050814f012c05580d103aa029a07dc3030602043a078c05d00b503b60e080d081a7055c09440b780ba00fc02f805b00ef01dc234806c816702b4062407180e202da052c0710165020e03880a480db020c036407780ee01b202bc05700d9033e08d806c819b044403640bf823201b205ec22b00d9021e043806c81470454036403d807a01b201fc03f00d90106020806c80bb01740364099860e072a04ac6ab04990246452807480130304004408d89ee05d2045c18502250226123807480f3027c03c408380ba022a03bc05d0119015e02e8088809b014c09e402f803e112a00cc33501e9004602680190022) (ReplayFast.packedGroup 6 0x3c0118d52801f001c007872f0ef6159c00190ef014d003e281810d0086004a003c017000e003c04f80c30022470c398870f25ca3142007c007021a140c05390ef0efe1e0c4478093002649740b1805100bd001e003800f1aa626940124007800e007404f809d0106006407e8027134a0112013c1590065006606280190061007606180110492009a003c09f086e00740058011000e030c1298027801643bc3bc81410435006e00d8026800b00140234059803601da003c005000d015e00d80b680ab001404240538036065200ac01502e10136002932a809700546d34049800a361a01cc0151ab100ce00280151cad00c600a80051d81004e0098196805f001400a8eca805b00546b3402b800a360a014c0051b01009600280151b15007e0028c5c803b001400a801d02b2395a00ec00500b2030c1ab809f134a02447278e33011a41740dc81630f0e01a48e5874304f6196411e40198026120423f86f5168d005e00180050026361c0078d9909f6043401490ef02561dfc0b1888f032d004e00b8189004a006400e83d50026000c00b8189003200741ea803f00ba048c00f80090065007e0168019007e009400f802b006200bc0714031803200b400f802b01e2081400b8189004a00741ea801300ba017c0b5803f003600140b0812d02f205746ad80bd01d2036c5488b4f0f5d00be3168e38803f00fc06680d88027017402f803f01e20014004803d00660814009936f10a2033407780d8803b006402e805f007e03c40128039000a005c0c483d302ee00742ea80c309020024019820500264dbc42880cd01b2021c57f84da803b00e400c805d007e03c400b8189003a173c047401d8032006c01283d300720dfc05b80ad1d7205dc1258eb703ca02ac4d684a51d6500660128039002e00441ea801f003a00c40c4802f000a020c09880191e8e0c1c197833b0cda012402684810012034a024ca911d72046c5a78c8b1ac5007600b81890072009400883d5005e007200fc017031200e4012801107aa00bc0308057003b001405580c30902037400481570d86012c00e805f03a600cc0c3855b03ae4dbc00f858c805f17540018d7c804b00e400291cd005e0124008808325ca00942ea84111dc6265a012c02f0092020c008801703120f4c0308057004a019402d4025802a00bc024808306ae00941528054804b01240178083002247340298049002200bc9728083002e0f6c1ab80390ace1a0c012899d0db6184c8fb899f0e0e19443fe806280cb0bac1cb84db0316063c0cc80970325016e02d801080c3004415682b11331015e4b4801080a7046c07289688093017402f816b007e00bc00b818900a601240aa806126d2015a030c05d00be00c405c80ca80a703c400d82eb00a6018401580310195018602e805f02d64da2024c04900ba017c0b5803f01e200bc00d8005002e06243ef80bf26d2014e01f805d0daa0b5c0134049807e179c17a8049018205540bc80d901c5012617a80390d0217a402e805f007e005c0c483d303e20e8407f81cc805f005417881c3239a0d5c00b818900a6012401789cf127e05b408a81831405016e4c482b313ad0156008899b056628ba017c01703124734002815700be058c017928501bd00be002815700be014c361805b002e0bc4025803903120f4c0b68065012e03ec2e781cd02aa49ac416802f0b5616b408b80c90df1014e8e6804b0036001400b818900ba03c408e805300be058c06f802780ba05ac084802680a7017402f8005265649ac02a404f802a31ba023c0151b1643546a34039802e071c8e68037802a368a013c05d013207d200bc01702b2005c011c00b014d005e0118357002e354a011c04f0046392c0138047006e354c27a8003013e00e473180731c6d00e62648038806f011c01384f5000a392c72a8e4f0992354c01b8e530cea4d0c3e28f272396391c27040379aa600140238e550046392c04f8e330122022c01b821523a206e43a2873703920d640294047800a39446a98e4b0046009c27a804680a7020c4c540478006061c26380398072047c1bb8876804f009c00a8e68804f120c2ea80a4804702940118015003612042ea8c87016d008e725805d000a02b402f8163004235346a784991aa218c485e86ea8043017401e401f819203aa00cc30f060201c200bc0c300050056355809b048a005c08d9253003201b404d8015003e006401080f080330044355809b01aa005c00a801f0046006404a807c80471aac04d80d5002e0054081801f800a002c03a811b003e09240614015802e026c12280150236494c035805b02d602ba010c01701360914355811b24a6035407d80470321005604d8245002e1aac08d92530a5603540118021002a079c02d805f03ea03ec0138081037e06740c680a2804f1aac7c8802680471aac04d811b01aa005c12292530062191c0fa805d02620cd40c84021802e026c122811b24a6031c355802303ea00846ba87dd00a606b4196807f01e6180c02340538d560354013c0170321008e04d811b0a4a14ac0338317037600cc01380230016026c1228f47014d008e438817a802f026c12280230236014c0338317016a00c400b81bb00c2034200bc6ab00a60c0c7c780170102026c06a824500463d1c0208011079e1f6423d8fb71aa5018609c801b0096465426a81b280a7)) (q (ReplayFast.packedGroup 3 0x1c4d2803d014e003c0028007134a00f46cb800f0032001400389a5007a126400580b30002108c3bc8795258a363a000c00f000a006400380170022002c4d2803d0166000401a803b043a078c02a8d5f02f2047400480528017003c0038005134a00f46a94005800e00bc0058005007200840014005800a00bc00a801b0006012c006802c8037001c007802f001600f401b40058022001c00c8041023a007404f804f0036001200ec003006d00660b18012802f003c0b54013801e017a008c00701e1003e02e800780221264005800f000e159c00180a88023001c2b38003001e001c01585e10051003e00385670006) (ReplayFast.packedGroup 2 0x1000a365a000c001000500160008019000a012426480070052105423792f30dd5001e003801f015a015a002c007007e00140568d8f00321bac3d587ad0ef61e240588ff4800b004400380130932016431e81e3009a2e12000c00f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26198 : (runProg 6 (evenMask 217) (s26198,get4 s26198 0) p26198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h46 h52 h72 h74 h85 h102 h103 h104 h108 h110 h111 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z970 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z5789,Z1649,Z1649⟩,⟨(R u121 Z2943 121),(R Z7315 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z176,Z4176,Z176,Z176⟩,⟨Z1158,Z5011,Z1158,Z1158⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R (R Z6278 u52 52) u116 116),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨Z3197,Z7536,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z554 91),Z4596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z5169,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),(R (R Z6802 u52 52) u116 116),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3316⟩,⟨⟨(R Z773 u111 111),(R (R Z4782 u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1527,Z5436,Z1527,Z1527⟩,⟨Z2786,(R Z6992 u6 6),Z2786,Z2786⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3996 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R (R Z4882 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R Z1733 u36 36) u38 38),Z5837,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2976 121),(R (R (R Z7388 u52 52) u111 111) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4258,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1201,Z5073,Z1201,Z1201⟩,⟨Z2170,Z6562,Z2170,Z2170⟩,⟨(R Z3258 u111 111),(R (R (R Z7678 u52 52) u111 111) u116 116),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z621,Z4710,Z621,Z621⟩,⟨(R u27 Z1396 27),Z5192,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2563 u52 52),Z6854,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3390⟩,⟨⟨Z809,(R (R Z4799 u8 8) u72 72),Z809,Z809⟩,⟨Z1548,Z5492,Z1548,Z1548⟩,⟨Z2831,(R (R (R Z7032 u6 6) u52 52) u116 116),Z2831,Z2831⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4034 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4916,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1801,(R (R Z6016 u52 52) u116 116),Z1801,Z1801⟩,⟨(R Z3074 u52 52),(R (R Z7430 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4406,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1232,Z5095,Z1232,Z1232⟩,⟨(R u44 Z2239 44),(R Z6719 u6 6),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3276,Z7740,Z3276,Z3276⟩⟩,⟨⟨Z670,(R (R Z4742 u8 8) u72 72),Z670,Z670⟩,⟨Z1446,Z5348,Z1446,Z1446⟩,⟨Z2632,(R (R (R Z6928 u6 6) u52 52) u116 116),Z2632,Z2632⟩,Z3517⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),Z5647,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7078 u52 52) u116 116),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,Z4957,Z1135,Z1135⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6082 u6 6) u111 111),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z3143 121),(R Z7480 u111 111),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4540,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1328 u10 10),Z5129,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6746,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3300,(R (R Z7849 u52 52) u116 116),Z3300,Z3300⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4761 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1505,Z5386,Z1505,Z1505⟩,⟨(R u101 Z2738 101),(R (R Z6954 u6 6) u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3574⟩,⟨⟨Z925,(R (R (R Z4839 u8 8) u36 36) u72 72),Z925,Z925⟩,⟨Z1628,Z5735,Z1628,Z1628⟩,⟨(R u57 Z2916 57),Z7126,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),(R (R Z4868 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z5805,Z1654,Z1654⟩,⟨(R u57 Z2947 57),(R Z7338 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z188 u72 72),Z4194,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1181,Z5021,Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z6362,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3206,(R (R Z7562 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z560,Z4624,Z560,Z560⟩,⟨(R u91 Z1383 91),Z5176,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u104 Z2481 104),(R (R Z6825 u52 52) u116 116),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3341⟩,⟨⟨Z777,(R (R Z4786 u8 8) u72 72),Z777,Z777⟩,⟨Z1535,Z5452,Z1535,Z1535⟩,⟨Z2794,(R Z6999 u6 6),Z2794,Z2794⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4004 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R (R Z4891 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1752,Z5850,Z1752,Z1752⟩,⟨(R u121 Z2980 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4300,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1208,Z5081,Z1208,Z1208⟩,⟨(R (R Z2217 u108 108) u111 111),(R (R (R Z6676 u52 52) u111 111) u116 116),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z7683 u52 52) u116 116),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z643 u5 5),Z4720,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1401 27),Z5251,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2584,(R (R Z6878 u52 52) u116 116),Z2584,Z2584⟩,Z3447⟩,⟨⟨Z816,(R (R (R Z4803 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨Z1552,Z5530,Z1552,Z1552⟩,⟨Z2841,(R Z7036 u6 6),Z2841,Z2841⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4042 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1097 21),Z4925,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1814 u103 103),(R Z6042 u6 6),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z3101 u108 108),(R Z7439 u111 111),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z488 74),Z4448,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1242,Z5099,Z1242,Z1242⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6726 u6 6) u111 111),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3280,(R (R Z7763 u52 52) u116 116),Z3280,Z3280⟩⟩,⟨⟨(R u46 Z681 46),(R (R Z4747 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1476,Z5364,Z1476,Z1476⟩,⟨(R Z2644 u116 116),(R Z6934 u6 6),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3524⟩,⟨⟨Z904,(R (R Z4824 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1592 91),(R Z5670 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2887,Z7084,Z2887,Z2887⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z4963,Z1139,Z1139⟩,⟨(R u101 Z1902 101),(R Z6090 u6 6),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3155,(R (R Z7485 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z509 74),Z4548,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1344,Z5135,Z1344,Z1344⟩,⟨Z2389,(R Z6774 u111 111),Z2389,Z2389⟩,Z3304⟩,⟨⟨Z731,(R (R Z4766 u8 8) u72 72),Z731,Z731⟩,⟨Z1509,Z5390,Z1509,Z1509⟩,⟨Z2764,(R Z6971 u6 6),Z2764,Z2764⟩,Z3593⟩,⟨⟨Z930,(R (R Z4845 u8 8) u72 72),Z930,Z930⟩,⟨Z1634,Z5747,Z1634,Z1634⟩,⟨(R u121 Z2931 121),(R Z7140 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3980 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R (R Z4872 u8 8) u72 72),Z989,Z989⟩,⟨Z1658,Z5812,Z1658,Z1658⟩,⟨(R u57 Z2952 57),(R (R Z7349 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z192 u72 72),Z4210,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,Z5033,Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R (R Z6480 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3210 u110 110),(R (R Z7639 u52 52) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u74 Z593 74),Z4660,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1388 91),Z5182,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2519 121),Z6830,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3355⟩,⟨⟨Z796,(R (R Z4790 u8 8) u72 72),Z796,Z796⟩,⟨Z1540,(R Z5470 u36 36),Z1540,Z1540⟩,⟨(R Z2803 u102 102),(R Z7006 u6 6),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4014 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1037 u116 116),(R (R Z4899 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1761 u102 102),Z5857,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7400,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z347 u72 72),Z4322,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1216,Z5086,Z1216,Z1216⟩,⟨(R u44 Z2224 44),(R (R Z6694 u52 52) u116 116),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3267,Z7695,Z3267,Z3267⟩⟩,⟨⟨Z654,Z4728,Z654,Z654⟩,⟨(R u91 Z1423 91),Z5305,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2588 u116 116),(R Z6891 u6 6),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3471⟩,⟨⟨(R Z827 u72 72),(R (R Z4807 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),Z5586,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2855 u103 103),(R (R Z7064 u52 52) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3756⟩⟩,⟨⟨⟨Z88,(R (R Z4048 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1104 21),Z4936,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 Z1851 104),(R Z6053 u6 6),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3106 57),(R (R Z7449 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4476 u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1252 u72 72),Z5111,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2322 101),(R Z6730 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3284,(R Z7788 u111 111),Z3284,Z3284⟩⟩,⟨⟨Z700,(R (R Z4751 u8 8) u72 72),Z700,Z700⟩,⟨Z1496,(R Z5373 u36 36),Z1496,Z1496⟩,⟨(R u37 Z2703 37),(R (R Z6941 u6 6) u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3550⟩,⟨⟨Z911,(R (R Z4829 u8 8) u72 72),Z911,Z911⟩,⟨Z1603,Z5678,Z1603,Z1603⟩,⟨Z2894,Z7107,Z2894,Z2894⟩,Z3824⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,⟨(R Z1143 u85 85),Z4968,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1970 37),Z6110,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u46 Z3174 46),(R Z7507 u111 111),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4560 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u74 Z1350 74),Z5146,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2404,Z6779,Z2404,Z2404⟩,Z3308⟩,⟨⟨Z752,(R (R Z4770 u8 8) u72 72),Z752,Z752⟩,⟨Z1513,Z5401,Z1513,Z1513⟩,⟨(R Z2776 u38 38),(R (R (R Z6978 u6 6) u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3615⟩,⟨⟨Z934,(R (R Z4850 u8 8) u72 72),Z934,Z934⟩,⟨Z1641,(R Z5753 u36 36),Z1641,Z1641⟩,⟨(R u121 Z2935 121),(R (R Z7169 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3988 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u52 52),(R (R Z4876 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5816,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2956 57),Z7360,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4242,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1197 u85 85),Z5066,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u46 (R u44 Z2128 44) 46),(R (R Z6520 u52 52) u116 116),(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,⟨Z3234,Z7650,Z3234,Z3234⟩⟩,⟨⟨(R u74 Z605 74),Z4680,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1392 91),Z5188,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2532 121),(R (R Z6844 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩,⟨⟨(R Z803 u8 8),(R (R Z4795 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1544,Z5478,Z1544,Z1544⟩,⟨Z2811,(R (R Z7028 u6 6) u111 111),Z2811,Z2811⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4024 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1041 u116 116),(R (R Z4903 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1786 u36 36),Z5870,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7407 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4352,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1225 u8 8),Z5090,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2230 44),Z6701,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3271,(R (R Z7727 u52 52) u116 116),Z3271,Z3271⟩⟩,⟨⟨Z665,(R (R Z4735 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1427 91),Z5318,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2592,(R Z6921 u6 6),Z2592,Z2592⟩,Z3495⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4812 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1566 27),Z5601,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2859,Z7071,Z2859,Z2859⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,Z4944,Z1113,Z1113⟩,⟨(R u37 Z1880 37),(R Z6060 u6 6),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z3136 121),(R (R Z7457 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4516 u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5116,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2345 46),Z6736,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3294,(R (R (R Z7843 u52 52) u111 111) u116 116),Z3294,Z3294⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4757 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1501,(R Z5381 u36 36),Z1501,Z1501⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6945 u6 6),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3566⟩,⟨⟨Z918,(R (R Z4835 u8 8) u72 72),Z918,Z918⟩,⟨Z1622,Z5705,Z1622,Z1622⟩,⟨(R u104 Z2901 104),(R (R Z7114 u52 52) u116 116),(R u104 Z2901 104),(R u104 Z2901 104)⟩,Z3829⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4162,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1147,Z5001,Z1147,Z1147⟩,⟨(R u37 Z1974 37),Z6162,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3186,Z7520,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z544 91),(R Z4580 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1355,Z5159,Z1355,Z1355⟩,⟨(R u46 Z2438 46),(R (R Z6789 u52 52) u116 116),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3312⟩,⟨⟨Z761,(R (R Z4776 u8 8) u72 72),Z761,Z761⟩,⟨Z1517,Z5415,Z1517,Z1517⟩,⟨Z2780,(R Z6982 u6 6),Z2780,Z2780⟩,Z3632⟩,⟨⟨(R u27 Z945 27),(R (R Z4855 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1645,(R Z5765 u36 36),Z1645,Z1645⟩,⟨(R u121 Z2939 121),(R Z7302 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,Z5793,Z1650,Z1650⟩,⟨(R u121 Z2944 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z182,Z4178,Z182,Z182⟩,⟨(R u21 Z1160 21),(R Z5013 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R (R Z6334 u52 52) u116 116),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨Z3199,(R (R (R Z7557 u52 52) u111 111) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z555 91),Z4608,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z5171,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6819,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3325⟩,⟨⟨(R Z774 u111 111),(R (R Z4783 u8 8) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1530,Z5441,Z1530,Z1530⟩,⟨Z2788,(R (R Z6996 u6 6) u111 111),Z2788,Z2788⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3998 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z4886 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R Z1734 u36 36) u38 38),Z5841,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2977 121),(R Z7389 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z300,(R Z4276 u36 36),Z300,Z300⟩,⟨Z1202,Z5074,Z1202,Z1202⟩,⟨(R u44 Z2171 44),(R (R Z6586 u52 52) u116 116),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z3259,(R Z7679 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R Z639 u5 5),Z4712,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1398 27),(R Z5198 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2573,(R (R (R Z6874 u52 52) u111 111) u116 116),Z2573,Z2573⟩,Z3441⟩,⟨⟨Z810,(R (R Z4800 u8 8) u72 72),Z810,Z810⟩,⟨Z1549,Z5508,Z1549,Z1549⟩,⟨Z2836,(R (R (R Z7033 u6 6) u52 52) u116 116),Z2836,Z2836⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4036 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4917,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1811,Z6018,Z1811,Z1811⟩,⟨Z3091,Z7431,Z3091,Z3091⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4408,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1236,Z5096,Z1236,Z1236⟩,⟨(R u44 Z2242 44),(R Z6720 u6 6),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3277,(R (R (R Z7759 u52 52) u111 111) u116 116),Z3277,Z3277⟩⟩,⟨⟨Z671,(R (R Z4743 u8 8) u72 72),Z671,Z671⟩,⟨Z1447,Z5354,Z1447,Z1447⟩,⟨Z2639,(R Z6929 u6 6),Z2639,Z2639⟩,Z3519⟩,⟨⟨Z883,(R (R Z4819 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1586 91),Z5649,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2881 u52 52),Z7079,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,Z4958,Z1136,Z1136⟩,⟨(R u101 Z1898 101),(R (R Z6084 u6 6) u111 111),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z3144 121),(R Z7481 u111 111),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4542,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1329,Z5131,Z1329,Z1329⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6765,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3301⟩,⟨⟨Z724,(R (R Z4762 u8 8) u72 72),Z724,Z724⟩,⟨Z1506,Z5387,Z1506,Z1506⟩,⟨(R u101 Z2740 101),(R (R (R Z6955 u6 6) u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3579⟩,⟨⟨Z926,(R (R Z4840 u8 8) u72 72),Z926,Z926⟩,⟨Z1630,Z5736,Z1630,Z1630⟩,⟨(R u57 Z2923 57),(R Z7132 u111 111),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3974 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),(R (R Z4869 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z5808,Z1655,Z1655⟩,⟨(R u57 Z2948 57),(R (R Z7339 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z189 u72 72),Z4198,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1182,Z5022,Z1182,Z1182⟩,⟨(R u121 Z2096 121),(R (R Z6386 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3207 u110 110),(R (R Z7563 u52 52) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z565,Z4636,Z565,Z565⟩,⟨(R u91 Z1384 91),Z5177,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2484 u108 108) u110 110) u111 111),Z6826,(R (R (R Z2484 u108 108) u110 110) u111 111),(R (R (R Z2484 u108 108) u110 110) u111 111)⟩,Z3351⟩,⟨⟨Z780,(R (R Z4787 u8 8) u72 72),Z780,Z780⟩,⟨Z1537,Z5457,Z1537,Z1537⟩,⟨Z2797,(R Z7000 u6 6),Z2797,Z2797⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4006 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,(R (R Z4892 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1753,Z5851,Z1753,Z1753⟩,⟨(R u121 Z2981 121),(R (R Z7394 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4314,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1210,Z5082,Z1210,Z1210⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z6688 u111 111),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z3264,(R (R Z7684 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z645,Z4722,Z645,Z645⟩,⟨(R u27 Z1403 27),Z5279,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2585,(R (R Z6879 u52 52) u116 116),Z2585,Z2585⟩,Z3449⟩,⟨⟨Z819,(R (R Z4804 u8 8) u72 72),Z819,Z819⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨Z2845,Z7056,Z2845,Z2845⟩,Z3752⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4043 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1099 21),Z4926,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1817 u103 103),(R Z6044 u6 6),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7440 u52 52) u116 116),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z489 74),Z4456,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1245,Z5100,Z1245,Z1245⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R (R Z6727 u6 6) u52 52) u116 116),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3281,(R (R Z7765 u52 52) u116 116),Z3281,Z3281⟩⟩,⟨⟨(R u46 Z687 46),(R (R Z4748 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1483,Z5365,Z1483,Z1483⟩,⟨(R Z2645 u116 116),(R Z6935 u6 6),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3525⟩,⟨⟨Z906,(R (R Z4826 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1596 91),Z5674,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u104 Z2888 104),(R Z7090 u111 111),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z4964,Z1140,Z1140⟩,⟨(R u101 Z1903 101),(R Z6094 u6 6),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z3158,Z7486,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z510 74),Z4550,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1345 74),Z5136,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2392,(R (R Z6775 u52 52) u116 116),Z2392,Z2392⟩,Z3305⟩,⟨⟨Z733,(R (R Z4767 u8 8) u72 72),Z733,Z733⟩,⟨Z1510,Z5393,Z1510,Z1510⟩,⟨Z2768,(R Z6972 u6 6),Z2768,Z2768⟩,Z3596⟩,⟨⟨Z931,(R (R Z4846 u8 8) u72 72),Z931,Z931⟩,⟨Z1635,Z5748,Z1635,Z1635⟩,⟨(R u121 Z2932 121),Z7143,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3982 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z992,(R (R Z4873 u8 8) u72 72),Z992,Z992⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5813,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2953 57),Z7351,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z193 u72 72),Z4226,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,Z5039,Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z6484,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3211,(R Z7647 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z596,Z4664,Z596,Z596⟩,⟨(R u91 Z1389 91),Z5184,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2523 121),(R (R Z6835 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3357⟩,⟨⟨(R Z799 u8 8),(R (R Z4791 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1541,Z5473,Z1541,Z1541⟩,⟨(R Z2804 u102 102),(R Z7007 u6 6),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4016 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u116 116),(R (R Z4900 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1762,Z5861,Z1762,Z1762⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7401,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4324,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1219,Z5087,Z1219,Z1219⟩,⟨(R u44 Z2226 44),(R (R Z6696 u52 52) u116 116),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3268,(R (R Z7701 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z656,Z4730,Z656,Z656⟩,⟨(R u91 Z1424 91),Z5308,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2589 u116 116),(R (R (R Z6897 u6 6) u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3472⟩,⟨⟨(R Z828 u72 72),(R (R Z4809 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z5587,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2856 u103 103),Z7066,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4050,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1106,Z4937,Z1106,Z1106⟩,⟨(R u104 Z1857 104),(R Z6055 u6 6),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3112 57),Z7450,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z496 74),Z4500,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1253 u72 72),Z5112,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2325 u110 110) u111 111),Z6732,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨Z3291,(R (R Z7791 u52 52) u116 116),Z3291,Z3291⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4752 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1498 u85 85),(R Z5374 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z6942 u6 6) u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3551⟩,⟨⟨Z913,(R (R Z4832 u8 8) u72 72),Z913,Z913⟩,⟨Z1606,Z5699,Z1606,Z1606⟩,⟨(R u104 Z2895 104),Z7108,(R u104 Z2895 104),(R u104 Z2895 104)⟩,Z3825⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4156,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1144 u85 85),Z4970,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1971 37),Z6122,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u46 Z3177 46),(R (R Z7508 u52 52) u116 116),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4568 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1351,(R Z5151 u36 36),Z1351,Z1351⟩,⟨Z2406,Z6781,Z2406,Z2406⟩,Z3309⟩,⟨⟨Z753,(R (R Z4773 u8 8) u72 72),Z753,Z753⟩,⟨Z1514,Z5402,Z1514,Z1514⟩,⟨(R Z2777 u38 38),(R Z6979 u6 6),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3616⟩,⟨⟨Z935,(R (R Z4851 u8 8) u72 72),Z935,Z935⟩,⟨Z1642,(R Z5755 u36 36),Z1642,Z1642⟩,⟨(R u121 Z2936 121),Z7295,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3990 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1013 u52 52),(R (R Z4879 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5820,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2973 121),(R Z7365 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z294 u72 72),Z4246,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1198 u85 85),Z5067,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u74 Z2152 74),Z6534,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z3239,(R (R Z7656 u52 52) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z608,Z4684,Z608,Z608⟩,⟨(R u91 Z1393 91),Z5189,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2537,Z6845,Z2537,Z2537⟩,Z3385⟩,⟨⟨Z804,(R (R Z4796 u8 8) u72 72),Z804,Z804⟩,⟨Z1545,Z5479,Z1545,Z1545⟩,⟨Z2813,(R (R Z7029 u6 6) u111 111),Z2813,Z2813⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4026 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1044 21),Z4904,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1787 u36 36),Z5871,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7408,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z406,Z4354,Z406,Z406⟩,⟨Z1228,Z5091,Z1228,Z1228⟩,⟨(R u44 Z2233 44),(R Z6713 u6 6),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3273,(R (R Z7728 u52 52) u116 116),Z3273,Z3273⟩⟩,⟨⟨Z666,(R (R Z4736 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1428 91),Z5331,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2593 u116 116),(R Z6922 u6 6),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3508⟩,⟨⟨(R u65 Z859 65),(R (R Z4813 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),Z5606,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2863,Z7072,Z2863,Z2863⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,Z4945,Z1132,Z1132⟩,⟨(R u37 Z1882 37),(R Z6062 u6 6),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z3137 121),Z7458,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4528,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5125,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2348 46),Z6737,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3296,(R (R (R Z7844 u52 52) u111 111) u116 116),Z3296,Z3296⟩⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1502,Z5382,Z1502,Z1502⟩,⟨(R u101 Z2729 101),(R Z6947 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3568⟩,⟨⟨Z920,(R (R Z4836 u8 8) u72 72),Z920,Z920⟩,⟨Z1623,Z5706,Z1623,Z1623⟩,⟨(R u104 Z2905 104),Z7116,(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4164,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1148,Z5004,Z1148,Z1148⟩,⟨(R u104 Z2054 104),Z6248,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z3188,(R (R Z7527 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z546 91),(R Z4584 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1371 27),Z5162,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 Z2439 46),Z6790,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3313⟩,⟨⟨Z764,(R (R Z4777 u8 8) u72 72),Z764,Z764⟩,⟨Z1518,Z5417,Z1518,Z1518⟩,⟨Z2781,(R Z6983 u6 6),Z2781,Z2781⟩,Z3633⟩,⟨⟨(R u27 Z954 27),(R (R Z4856 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,(R Z5767 u36 36),Z1646,Z1646⟩,⟨(R u121 Z2940 121),(R (R Z7303 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z973 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,Z5796,Z1652,Z1652⟩,⟨(R u121 Z2945 121),Z7332,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z183,Z4180,Z183,Z183⟩,⟨(R u21 Z1164 21),(R Z5014 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R (R Z6336 u52 52) u116 116),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨Z3202,(R Z7559 u111 111),Z3202,Z3202⟩⟩,⟨⟨(R u91 Z557 91),Z4614,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z5172,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2451 46),Z6820,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3326⟩,⟨⟨(R Z775 u111 111),(R (R Z4784 u8 8) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1531,Z5443,Z1531,Z1531⟩,⟨Z2790,(R (R (R Z6997 u6 6) u52 52) u116 116),Z2790,Z2790⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4000 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,(R (R Z4887 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R Z1735 u36 36) u38 38),Z5847,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2978 121),(R Z7390 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4288,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1205,Z5076,Z1205,Z1205⟩,⟨(R u44 Z2175 44),(R (R Z6588 u52 52) u116 116),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z3260 u111 111),(R Z7680 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z640 u5 5),Z4714,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1399 27),Z5233,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2574,(R Z6875 u111 111),Z2574,Z2574⟩,Z3443⟩,⟨⟨Z813,(R (R Z4801 u8 8) u72 72),Z813,Z813⟩,⟨Z1550,Z5510,Z1550,Z1550⟩,⟨Z2837,(R Z7034 u6 6),Z2837,Z2837⟩,Z3747⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4038 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1095,Z4919,Z1095,Z1095⟩,⟨(R Z1812 u103 103),(R Z6038 u6 6),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7434,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4432 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,Z5097,Z1238,Z1238⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6721 u6 6),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3278,(R Z7760 u111 111),Z3278,Z3278⟩⟩,⟨⟨Z674,(R (R Z4744 u8 8) u72 72),Z674,Z674⟩,⟨(R u21 Z1455 21),Z5361,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2641 u116 116),(R Z6930 u6 6),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3521⟩,⟨⟨Z896,(R (R Z4822 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1590 91),Z5661,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2882 u40 40) u52 52),Z7080,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z4960,Z1137,Z1137⟩,⟨(R u101 Z1899 101),(R (R (R Z6086 u6 6) u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z3149 121),(R (R Z7483 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4544,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1330 u10 10),Z5132,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6767,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3302⟩,⟨⟨Z726,(R (R Z4764 u8 8) u72 72),Z726,Z726⟩,⟨Z1507,Z5388,Z1507,Z1507⟩,⟨(R Z2748 u85 85),(R Z6956 u6 6),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3589⟩,⟨⟨Z927,(R (R Z4842 u8 8) u72 72),Z927,Z927⟩,⟨Z1631,Z5737,Z1631,Z1631⟩,⟨(R u57 Z2929 57),(R (R Z7133 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3976 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),(R (R Z4870 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,Z5809,Z1656,Z1656⟩,⟨(R u57 Z2949 57),Z7340,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z190 u72 72),Z4202,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1183,Z5026,Z1183,Z1183⟩,⟨(R u121 Z2100 121),(R (R Z6388 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3208 u110 110),Z7633,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u44 Z583 44),Z4640,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1385 91),Z5180,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2490 57),Z6827,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3352⟩,⟨⟨Z783,(R (R Z4788 u8 8) u72 72),Z783,Z783⟩,⟨Z1538,Z5462,Z1538,Z1538⟩,⟨(R Z2800 u102 102),(R (R Z7004 u6 6) u111 111),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4008 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z4896 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1754,Z5852,Z1754,Z1754⟩,⟨(R u121 Z2982 121),Z7395,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4316,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1212,Z5083,Z1212,Z1212⟩,⟨(R Z2220 u108 108),(R (R Z6690 u52 52) u116 116),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3265,Z7685,Z3265,Z3265⟩⟩,⟨⟨Z647,Z4724,Z647,Z647⟩,⟨(R u91 Z1421 91),Z5281,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2586,Z6881,Z2586,Z2586⟩,Z3469⟩,⟨⟨Z822,(R (R Z4805 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1554 27),Z5556,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2850,Z7057,Z2850,Z2850⟩,Z3753⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4044 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1100 21),Z4932,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u104 Z1845 104),(R Z6046 u6 6),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7444,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z491 74),Z4460,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1250 u72 72),Z5101,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2291 37),(R Z6728 u6 6),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3282,Z7766,Z3282,Z3282⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4749 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1494 u85 85),Z5366,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2646,(R Z6936 u6 6),Z2646,Z2646⟩,Z3545⟩,⟨⟨Z908,(R (R Z4827 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1597 91),Z5676,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2889,(R (R Z7091 u52 52) u116 116),Z2889,Z2889⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z4966,Z1141,Z1141⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z6096 u6 6),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z3160,Z7487,Z3160,Z3160⟩⟩,⟨⟨(R u74 Z511 74),Z4552,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1347 74),Z5137,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2401,Z6776,Z2401,Z2401⟩,Z3306⟩,⟨⟨Z737,(R (R Z4768 u8 8) u72 72),Z737,Z737⟩,⟨Z1511,Z5394,Z1511,Z1511⟩,⟨Z2771,(R Z6973 u6 6),Z2771,Z2771⟩,Z3613⟩,⟨⟨Z932,(R (R Z4847 u8 8) u72 72),Z932,Z932⟩,⟨Z1636,Z5750,Z1636,Z1636⟩,⟨(R u121 Z2933 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3986 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,(R (R Z4874 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5814,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2954 57),(R Z7357 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4238,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1195 u85 85),Z5061,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2112,Z6486,Z2112,Z2112⟩,⟨Z3219,(R (R Z7648 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u74 Z602 74),Z4668,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1390 91),Z5185,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2525 121),Z6837,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3359⟩,⟨⟨(R Z801 u8 8),(R (R Z4792 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,Z5474,Z1542,Z1542⟩,⟨(R Z2805 u102 102),(R Z7008 u6 6),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3666⟩⟩,⟨⟨⟨Z35,(R (R Z4020 u8 8) u72 72),Z35,Z35⟩,⟨(R Z1039 u116 116),(R (R Z4901 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1763 u102 102),Z5866,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7402,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4326,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1223,Z5088,Z1223,Z1223⟩,⟨(R u44 Z2227 44),(R (R Z6698 u52 52) u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3269,Z7703,Z3269,Z3269⟩⟩,⟨⟨Z657,Z4732,Z657,Z657⟩,⟨(R u91 Z1425 91),Z5312,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2590 u116 116),(R Z6917 u6 6),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3475⟩,⟨⟨(R Z829 u72 72),(R (R Z4810 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),Z5594,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2857 u103 103),Z7068,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4062,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1108,(R Z4942 u36 36),Z1108,Z1108⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6056 u6 6),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z3118 57),Z7451,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4502,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5113,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2341 46),Z6733,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3292,(R (R Z7792 u52 52) u116 116),Z3292,Z3292⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4753 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1499 u85 85),(R Z5379 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6943 u6 6),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3563⟩,⟨⟨Z914,(R (R Z4833 u8 8) u72 72),Z914,Z914⟩,⟨Z1620,Z5700,Z1620,Z1620⟩,⟨(R u104 Z2899 104),Z7109,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4158,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),Z4971,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1972 37),(R Z6150 u111 111),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u46 Z3178 46),Z7512,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4572 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u74 Z1352 74),(R Z5153 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2435,Z6782,Z2435,Z2435⟩,Z3310⟩,⟨⟨Z755,(R (R (R Z4774 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨Z1515,Z5412,Z1515,Z1515⟩,⟨(R Z2778 u38 38),(R Z6980 u6 6),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3619⟩,⟨⟨Z936,(R (R Z4852 u8 8) u72 72),Z936,Z936⟩,⟨Z1643,(R Z5757 u36 36),Z1643,Z1643⟩,⟨(R u121 Z2937 121),Z7296,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3992 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),(R (R Z4880 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5822,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2974 121),(R (R Z7366 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4250,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1199,Z5069,Z1199,Z1199⟩,⟨(R u74 Z2163 74),(R (R Z6556 u52 52) u116 116),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z3246,Z7657,Z3246,Z3246⟩⟩,⟨⟨(R Z616 u108 108),Z4688,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨Z2541,(R Z6851 u111 111),Z2541,Z2541⟩,Z3386⟩,⟨⟨Z806,(R (R Z4797 u8 8) u72 72),Z806,Z806⟩,⟨Z1546,Z5480,Z1546,Z1546⟩,⟨Z2815,(R (R Z7030 u6 6) u111 111),Z2815,Z2815⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4028 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4907,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1788 u36 36),Z5872,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7424,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4362,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1229,(R Z5092 u36 36),Z1229,Z1229⟩,⟨(R u44 Z2235 44),(R Z6715 u6 6),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3274,(R (R Z7729 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨Z668,(R (R Z4740 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1429 91),Z5338,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2594,(R Z6923 u6 6),Z2594,Z2594⟩,Z3510⟩,⟨⟨(R u65 Z866 65),(R (R Z4814 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5636,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2868,Z7073,Z2868,Z2868⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,Z4948,Z1133,Z1133⟩,⟨(R u37 Z1883 37),(R Z6064 u6 6),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z3138 121),Z7459,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4532,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5127,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6743 u111 111),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3297,(R (R (R Z7845 u52 52) u111 111) u116 116),Z3297,Z3297⟩⟩,⟨⟨Z711,(R (R Z4759 u8 8) u72 72),Z711,Z711⟩,⟨Z1503,Z5383,Z1503,Z1503⟩,⟨(R u101 Z2732 101),(R Z6949 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3570⟩,⟨⟨Z922,(R (R Z4837 u8 8) u72 72),Z922,Z922⟩,⟨Z1626,Z5707,Z1626,Z1626⟩,⟨(R Z2907 u116 116),Z7118,(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4168,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1151 21),Z5007,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6254,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨Z3193,Z7528,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z548 91),(R Z4588 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),Z5163,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2441 44),Z6794,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3314⟩,⟨⟨Z771,(R (R Z4780 u8 8) u72 72),Z771,Z771⟩,⟨Z1519,Z5431,Z1519,Z1519⟩,⟨Z2783,(R (R (R Z6988 u6 6) u52 52) u116 116),Z2783,Z2783⟩,Z3635⟩,⟨⟨(R u91 Z964 91),(R (R Z4857 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,(R Z5771 u36 36),Z1647,Z1647⟩,⟨(R u121 Z2941 121),Z7304,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z5799,Z1653,Z1653⟩,⟨Z2946,Z7333,Z2946,Z2946⟩⟩,⟨⟨Z187,Z4182,Z187,Z187⟩,⟨Z1180,(R Z5018 u36 36),Z1180,Z1180⟩,⟨(R u57 Z2067 57),Z6348,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3205 u110 110),(R (R Z7561 u52 52) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u91 Z558 91),Z4616,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z5175,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2454 44),(R Z6824 u111 111),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3339⟩,⟨⟨(R Z776 u111 111),(R (R Z4785 u8 8) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1534,Z5445,Z1534,Z1534⟩,⟨Z2792,(R Z6998 u6 6),Z2792,Z2792⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4002 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1026,(R (R Z4888 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1737 u38 38),Z5848,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4298,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1206,Z5079,Z1206,Z1206⟩,⟨Z2211,Z6589,Z2211,Z2211⟩,⟨(R Z3262 u111 111),(R (R Z7682 u52 52) u116 116),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z642 u5 5),Z4716,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1400 27),Z5247,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2577,(R Z6876 u111 111),Z2577,Z2577⟩,Z3446⟩,⟨⟨Z815,(R (R Z4802 u8 8) u72 72),Z815,Z815⟩,⟨Z1551,Z5521,Z1551,Z1551⟩,⟨Z2839,(R Z7035 u6 6),Z2839,Z2839⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4040 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1096 21),Z4920,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1813 u103 103),(R Z6040 u6 6),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z3100 u116 116),Z7435,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z486 74),Z4444,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1240,Z5098,Z1240,Z1240⟩,⟨Z2276,(R Z6722 u6 6),Z2276,Z2276⟩,⟨Z3279,(R Z7761 u111 111),Z3279,Z3279⟩⟩,⟨⟨(R u46 Z675 46),(R (R Z4746 u8 8) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1470,(R Z5363 u36 36),Z1470,Z1470⟩,⟨(R Z2642 u116 116),(R Z6931 u6 6),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3522⟩,⟨⟨Z898,(R (R Z4823 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1591 91),(R Z5663 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2884 u40 40) u52 52),Z7083,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z4962,Z1138,Z1138⟩,⟨(R u101 Z1901 101),(R (R (R Z6088 u6 6) u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z3150 121),(R (R Z7484 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4546,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1331 u10 10),Z5134,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2388,Z6768,Z2388,Z2388⟩,Z3303⟩,⟨⟨Z728,(R (R Z4765 u8 8) u72 72),Z728,Z728⟩,⟨Z1508,Z5389,Z1508,Z1508⟩,⟨Z2753,(R Z6958 u6 6),Z2753,Z2753⟩,Z3591⟩,⟨⟨Z929,(R (R Z4843 u8 8) u72 72),Z929,Z929⟩,⟨Z1632,Z5744,Z1632,Z1632⟩,⟨(R u121 Z2930 121),Z7135,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3978 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,(R (R Z4871 u8 8) u72 72),Z985,Z985⟩,⟨Z1657,Z5811,Z1657,Z1657⟩,⟨(R u57 Z2950 57),Z7343,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z191,Z4206,Z191,Z191⟩,⟨Z1184,Z5029,Z1184,Z1184⟩,⟨(R u121 Z2102 121),(R (R Z6478 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3209 u110 110),(R Z7638 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u74 Z592 74),Z4652,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1387 91),Z5181,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2516 121),Z6829,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩,⟨⟨Z789,(R (R (R Z4789 u8 8) u36 36) u72 72),Z789,Z789⟩,⟨Z1539,(R Z5465 u36 36),Z1539,Z1539⟩,⟨(R Z2802 u102 102),(R (R (R Z7005 u6 6) u52 52) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,(R (R Z4898 u8 8) u72 72),Z1036,Z1036⟩,⟨(R Z1760 u102 102),Z5854,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7399,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z343,Z4320,Z343,Z343⟩,⟨Z1214,Z5084,Z1214,Z1214⟩,⟨(R (R Z2221 u108 108) u111 111),(R (R Z6692 u52 52) u116 116),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨Z3266,(R (R Z7693 u52 52) u116 116),Z3266,Z3266⟩⟩,⟨⟨Z648,Z4726,Z648,Z648⟩,⟨(R u91 Z1422 91),Z5283,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2587,(R Z6889 u6 6),Z2587,Z2587⟩,Z3470⟩,⟨⟨(R Z824 u72 72),(R (R Z4806 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z5584,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2853 u103 103),Z7058,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4046 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1102 21),Z4933,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1848,(R Z6048 u6 6),Z1848,Z1848⟩,⟨Z3105,(R Z7448 u111 111),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z492 74),Z4470,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1251 u72 72),Z5103,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2320 101),(R Z6729 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3283,(R (R (R Z7787 u52 52) u111 111) u116 116),Z3283,Z3283⟩⟩,⟨⟨Z699,(R (R Z4750 u8 8) u72 72),Z699,Z699⟩,⟨(R Z1495 u85 85),Z5370,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2700,(R Z6937 u6 6),Z2700,Z2700⟩,Z3546⟩,⟨⟨Z910,(R (R (R Z4828 u8 8) u36 36) u72 72),Z910,Z910⟩,⟨(R u91 Z1598 91),Z5677,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u104 Z2893 104),Z7093,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3823⟩⟩,⟨⟨⟨Z139,(R Z4150 u36 36),Z139,Z139⟩,⟨(R Z1142 u85 85),Z4967,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1969 37),(R Z6100 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u46 Z3172 46),Z7502,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z512,(R Z4556 u36 36),Z512,Z512⟩,⟨Z1348,Z5144,Z1348,Z1348⟩,⟨Z2403,Z6777,Z2403,Z2403⟩,Z3307⟩,⟨⟨Z739,(R (R Z4769 u8 8) u72 72),Z739,Z739⟩,⟨Z1512,Z5400,Z1512,Z1512⟩,⟨(R Z2774 u38 38),(R (R Z6977 u6 6) u111 111),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3614⟩,⟨⟨Z933,(R (R (R Z4849 u8 8) u36 36) u72 72),Z933,Z933⟩,⟨Z1640,Z5751,Z1640,Z1640⟩,⟨(R u121 Z2934 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3987 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,(R (R Z4875 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5815,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2955 57),Z7359,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4240,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1196 u85 85),Z5065,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2117,(R (R Z6518 u52 52) u116 116),Z2117,Z2117⟩,⟨Z3233,Z7649,Z3233,Z3233⟩⟩,⟨⟨(R u74 Z603 74),Z4672,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1391 91),Z5187,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2529 121),(R Z6843 u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨(R Z802 u8 8),(R (R Z4793 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1543,Z5476,Z1543,Z1543⟩,⟨Z2806,(R (R (R (R Z7027 u6 6) u52 52) u111 111) u116 116),Z2806,Z2806⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4022 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u116 116),(R (R Z4902 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7406 u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4348,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1224 u8 8),Z5089,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2229 44),(R (R Z6700 u52 52) u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3270,(R (R (R Z7723 u52 52) u111 111) u116 116),Z3270,Z3270⟩⟩,⟨⟨Z660,(R (R Z4733 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1426 91),Z5313,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2591 u116 116),(R Z6920 u6 6),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3491⟩,⟨⟨Z830,(R (R Z4811 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1565 27),Z5596,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2858 u103 103),Z7070,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4084 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,Z4943,Z1110,Z1110⟩,⟨(R u37 Z1879 37),(R Z6058 u6 6),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z3132 121),Z7452,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4506,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5115,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2342 46),Z6734,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3293,(R (R Z7793 u52 52) u116 116),Z3293,Z3293⟩⟩,⟨⟨Z705,(R (R Z4754 u8 8) u72 72),Z705,Z705⟩,⟨Z1500,(R Z5380 u36 36),Z1500,Z1500⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6944 u6 6),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3564⟩,⟨⟨Z916,(R (R Z4834 u8 8) u72 72),Z916,Z916⟩,⟨Z1621,Z5703,Z1621,Z1621⟩,⟨Z2900,(R Z7113 u111 111),Z2900,Z2900⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4160,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1146 u85 85),Z4976,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z6154 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3180,(R (R Z7518 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u91 Z541 91),(R Z4576 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u74 Z1353 74),(R Z5155 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z6788 u111 111),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3311⟩,⟨⟨Z758,(R (R Z4775 u8 8) u72 72),Z758,Z758⟩,⟨Z1516,Z5413,Z1516,Z1516⟩,⟨(R Z2779 u38 38),(R Z6981 u6 6),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3620⟩,⟨⟨(R u27 Z941 27),(R (R Z4854 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,(R Z5761 u36 36),Z1644,Z1644⟩,⟨(R u121 Z2938 121),Z7297,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3994 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1015 u52 52),(R (R Z4881 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1712,Z5834,Z1712,Z1712⟩,⟨(R u121 Z2975 121),Z7367,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4254,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1200 u85 85),Z5072,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2164 u108 108) u110 110),Z6557,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨Z3252,Z7658,Z3252,Z3252⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨(R u27 Z1395 27),Z5191,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2560,Z6853,Z2560,Z2560⟩,Z3388⟩,⟨⟨Z807,(R (R Z4798 u8 8) u72 72),Z807,Z807⟩,⟨Z1547,Z5485,Z1547,Z1547⟩,⟨Z2830,(R (R (R Z7031 u6 6) u52 52) u116 116),Z2830,Z2830⟩,Z3743⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4032 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4910,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1799,(R (R Z6014 u52 52) u116 116),Z1799,Z1799⟩,⟨Z3052,(R Z7429 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4366,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1231,Z5093,Z1231,Z1231⟩,⟨(R u44 Z2236 44),(R Z6717 u6 6),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3275,Z7739,Z3275,Z3275⟩⟩,⟨⟨Z669,(R (R (R Z4741 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨(R u91 Z1430 91),Z5339,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2616 u52 52),(R (R Z6927 u6 6) u111 111),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3512⟩,⟨⟨(R u65 Z872 65),(R (R Z4815 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1584 91),Z5639,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2874,(R Z7077 u111 111),Z2874,Z2874⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,(R Z4956 u36 36),Z1134,Z1134⟩,⟨(R u37 Z1885 37),(R Z6068 u6 6),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z3142 121),(R (R (R Z7479 u52 52) u111 111) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z502 74),Z4538,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5128 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z6744 u52 52) u116 116),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3299,(R Z7846 u111 111),Z3299,Z3299⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4760 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1504,Z5385,Z1504,Z1504⟩,⟨(R u101 Z2734 101),(R Z6950 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3572⟩,⟨⟨Z924,(R (R Z4838 u8 8) u72 72),Z924,Z924⟩,⟨Z1627,Z5734,Z1627,Z1627⟩,⟨(R u57 Z2915 57),(R (R Z7124 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3835⟩⟩,⟨⟨⟨Z175,Z4174,Z175,Z175⟩,⟨(R u21 Z1152 21),Z5008,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R Z6276 u111 111),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨Z3195,(R (R Z7535 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z550 91),Z4592,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),Z5165,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2442 44),(R Z6801 u111 111),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3315⟩,⟨⟨(R Z772 u111 111),(R (R Z4781 u8 8) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1520,Z5432,Z1520,Z1520⟩,⟨Z2784,(R Z6990 u6 6),Z2784,Z2784⟩,Z3637⟩,⟨⟨(R u91 Z967 91),(R (R Z4858 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,(R Z5784 u36 36),Z1648,Z1648⟩,⟨(R u121 Z2942 121),Z7306,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26198 ok26198)
