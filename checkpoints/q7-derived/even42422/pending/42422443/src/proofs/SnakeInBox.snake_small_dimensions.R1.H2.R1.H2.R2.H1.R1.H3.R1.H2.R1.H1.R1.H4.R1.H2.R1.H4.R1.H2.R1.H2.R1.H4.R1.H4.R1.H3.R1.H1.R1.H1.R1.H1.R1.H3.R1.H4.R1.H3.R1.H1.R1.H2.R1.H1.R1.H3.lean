import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s24965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350046027806) (lf 57349) (lf 57349)) (node (lf 3288670245) (lf 7231916385199915925512) (lf 3288670245) (lf 3288670245)) (lf 135254830145686) (lf 70926889590849)) (node (node (lf 1155211) (lf 9150620972045170425880) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410574) (lf 120955675049996) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1876069) (lf 3424567)) (node (node (lf 10268893321) (lf 1153019920025387016) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 8117450182627737239578) (lf 12953526453) (lf 12953526453)) (lf 139104127590573) (lf 11275427880)) (node (node (lf 8191075032088930599054) (lf 13154803780) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691323553) (lf 140748495257636) (lf 106115691323553) (lf 106115691323553)) (lf 2089207) (lf 95666840666158))) (node (node (node (lf 1204359) (lf 105564659515436) (lf 1204359) (lf 1204359)) (node (lf 828759099802173576) (lf 140746616209416) (lf 828759099802173576) (lf 828759099802173576)) (lf 14967070875) (lf 3318163)) (node (node (lf 1216014783430770703) (lf 8412580081105698816040) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318524526761) (lf 7231817309306648477710) (lf 97318524526761) (lf 97318524526761)) (lf 9003074083391570215076) (lf 3260747)) (node (node (lf 120409073901723) (lf 999897532962947084) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 9445804907121590779930) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 139654017663150) (lf 15436177510)) (node (node (lf 10805829789) (lf 17181335680) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 140749300564016) (lf 1613893) (lf 1613893)) (lf 16980599003) (lf 1035953271707844708))) (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 8191048000041778364428) (lf 59926672416805) (lf 59926672416805)) (lf 14832803997) (lf 3211535)) (node (node (lf 12147990675) (lf 9150548925446248644652) (lf 12147990675) (lf 12147990675)) (node (lf 1482805) (lf 8117360104038119899150) (lf 1482805) (lf 1482805)) (lf 8121098281) (lf 3178861)) (node (node (lf 14832345243) (lf 1112479278249050138) (lf 14832345243) (lf 14832345243)) (node (lf 864793395117523100) (lf 8117450185926272122912) (lf 864793395117523100) (lf 864793395117523100)) (lf 2007251) (lf 711654512359882780)) (node (node (lf 55528894308389) (lf 8190984947447971807240) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794243) (lf 8707863109667572662340) (lf 1794243) (lf 1794243)) (lf 17249050869) (lf 1144052853146370172))) (node (node (node (lf 11208302727) (lf 17046683760) (lf 11208302727) (lf 11208302727)) (node (lf 7449485359) (lf 8707601870102859120652) (lf 7449485359) (lf 7449485359)) (lf 17248805085) (lf 3162411)) (node (node (lf 954862087519273092) (lf 1112466082901360648) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466535) (lf 6051252716781923729434) (lf 1466535) (lf 1466535)) (lf 1126030764565946594) (lf 3219847)) (node (node (lf 52231030431759) (lf 882803944261713956) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325103) (lf 9445804910420125663264) (lf 12819325103) (lf 12819325103)) (lf 8389566549) (lf 774711504212951080)) (node (node (lf 8412490009117514285188) (lf 8117261021547782684680) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8043744303020015894674) (lf 9445804943405474496604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204578824415) (lf 94568469331996)))) (node (node (node (node (lf 155655) (lf 95668786282536) (lf 155655) (lf 155655)) (node (lf 3825541129) (lf 8707655911099364409352) (lf 3825541129) (lf 3825541129)) (lf 8120868889) (lf 14167680482238152966208)) (node (node (lf 147336437276676) (lf 8412471988117571960860) (lf 147336437276676) (lf 147336437276676)) (node (lf 26941189365801) (lf 140746884644876) (lf 26941189365801) (lf 26941189365801)) (lf 59930162274341) (lf 3440961)) (node (node (lf 12416393353) (lf 1112473779751305228) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 122056126218266) (lf 12953526441) (lf 12953526441)) (lf 1135037413930598572) (lf 11678081070)) (node (node (lf 8191210140077751713934) (lf 1062957276212330564) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 9445723847825856102436) (lf 17248559289) (lf 17248559289)) (lf 1056889) (lf 1116994971498381370))) (node (node (node (lf 1335435) (lf 136350985551916) (lf 1335435) (lf 1335435)) (node (lf 1342130966160048162) (lf 9445723832432693313544) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1810525) (lf 3211529)) (node (node (lf 86871016292486) (lf 9150611973642008690728) (lf 86871016292486) (lf 86871016292486)) (node (lf 97318457409704) (lf 6493974567954688507918) (lf 97318457409704) (lf 97318457409704)) (lf 1108016365720846502) (lf 3227993)) (node (node (lf 8043618172539877081226) (lf 1071955127001006092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980074677) (lf 8117306070738196004896) (lf 16980074677) (lf 16980074677)) (lf 62129856946225) (lf 1597552)) (node (node (lf 10805813401) (lf 1112518865097424988) (lf 10805813401) (lf 10805813401)) (node (lf 11953940565910645915652) (lf 9445723854422925869104) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17114816699) (lf 1144039662764933220))) (node (node (node (lf 1155205) (lf 14227996756) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 6051252709085342334988) (lf 97318390243469) (lf 97318390243469)) (lf 69825364418591) (lf 3326223)) (node (node (lf 12147990681) (lf 9298276011418640646208) (lf 12147990681) (lf 12147990681)) (node (lf 1515701) (lf 9445525677347623534606) (lf 1515701) (lf 1515701)) (lf 7449976939) (lf 3309933)) (node (node (lf 14832378013) (lf 882803943993278496) (lf 14832378013) (lf 14832378013)) (node (lf 1135009372759752860) (lf 120957017227296) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 2023635) (lf 756691608145297438)) (node (node (lf 88255274414891845003001860) (lf 6051171642093026263048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1925259) (lf 129757136912476) (lf 1925259) (lf 1925259)) (lf 16980549869) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 6198808653873847435288) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 96766418878476) (lf 7449468943) (lf 7449468943)) (lf 17248805025) (lf 3326251)) (node (node (lf 10671562903) (lf 1112485874110955528) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 8781370839695903424538) (lf 2023615) (lf 2023615)) (lf 68727060930661) (lf 3539325)) (node (node (lf 122606352326811) (lf 1112510065246175268) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325167) (lf 8191147092427720228900) (lf 17114325167) (lf 17114325167)) (lf 16712114405) (lf 1026927928699289640)) (node (node (lf 1368103) (lf 6051252706886319079432) (lf 1368103) (lf 1368103)) (lf 121510330785989) (lf 9445881521099734106302) (lf 117658213859356)))) (node (node (node (node (lf 548883) (lf 117659019165736) (lf 548883) (lf 548883)) (node (lf 101716705222821) (lf 8191237149027105013768) (lf 101716705222821) (lf 101716705222821)) (lf 6241869851) (lf 17249067257)) (node (node (lf 774704907278172292) (lf 7084324429206577840156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446959) (lf 9445723834631716569100) (lf 62126769446959) (lf 62126769446959)) (lf 134706081079493) (lf 3195205)) (node (node (lf 50031738724379) (lf 1112479277309526028) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622825) (lf 8191345245313766752282) (lf 16711622825) (lf 16711622825)) (lf 69826572574767) (lf 13087752250)) (node (node (lf 35736342732825) (lf 14765416540) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288670369) (lf 107763951239216) (lf 106115288670369) (lf 106115288670369)) (lf 1153058410315284664) (lf 107215269527616))) (node (node (node (lf 1597603) (lf 11677859886) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8781713103371979554824) (lf 1417261) (lf 1417261)) (lf 1567303803656110108) (lf 3326217)) (node (node (lf 1204243) (lf 1144006672785473576) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 8707583856803861233678) (lf 434227) (lf 434227)) (lf 8121016421) (lf 3277149)) (node (node (lf 51129237069837) (lf 792711603165724686) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953493661) (lf 7231916398394055458848) (lf 12953493661) (lf 12953493661)) (lf 8657969261) (lf 16912572540)) (node (node (lf 1335331) (lf 1153057310131617900) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 122058944790596) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2072701) (lf 136348770959472))) (node (node (node (lf 1613957) (lf 136353804124246) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 8191075021639542636556) (lf 130304007577741) (lf 130304007577741)) (lf 12913288357382577569822) (lf 3178785)) (node (node (lf 14295670937) (lf 1117018059967430756) (lf 14295670937) (lf 14295670937)) (node (lf 2007221) (lf 9445615749340171108366) (lf 2007221) (lf 2007221)) (lf 8255299691) (lf 3285391)) (node (node (lf 1302559) (lf 16577200160) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 140748226822176) (lf 4362592303) (lf 4362592303)) (lf 1859795) (lf 837756401438113822)) (node (node (lf 99517145063587) (lf 8190993954647226564616) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449731087) (lf 130856782774366) (lf 7449731087) (lf 7449731087)) (lf 2089087) (lf 117657945423896))) (node (node (node (lf 9740061028098481635332) (lf 756688307798474776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015240155279) (lf 8781442889593360089100) (lf 105015240155279) (lf 105015240155279)) (lf 2105505) (lf 3244337)) (node (node (lf 14429642899) (lf 999897532694511624) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9445471640749164757018) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 13429788193594314408036) (lf 3178881)) (node (node (lf 122608365609119) (lf 1112518861339328548) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862469153) (lf 8117450188125295378468) (lf 70922862469153) (lf 70922862469153)) (lf 16980549845) (lf 107213658914856)) (node (node (lf 15503532199) (lf 8707583853505326350344) (lf 15503532199) (lf 15503532199)) (lf 14832804037) (lf 2105473) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 136350717116456) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 120955406614536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16846135515) (lf 17249050817)) (node (node (lf 1171471) (lf 9150611967044938924060) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 8781713105571002810380) (lf 62126769446953) (lf 62126769446953)) (lf 1099008066820260036) (lf 3342661)) (node (node (lf 87421711769747) (lf 12013633548) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254873627) (lf 8707863086577828479002) (lf 8254873627) (lf 8254873627)) (lf 140203773485231) (lf 14362435670)) (node (node (lf 1297071879269629976) (lf 15972810803) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 811075) (lf 120958090969136) (lf 811075) (lf 811075)) (lf 8389615675) (lf 1135014321366990912))) (node (node (node (lf 4630585349) (lf 116561118134336) (lf 4630585349) (lf 4630585349)) (node (lf 3020201997) (lf 78074720927756) (lf 3020201997) (lf 3020201997)) (lf 14832853205) (lf 3260685)) (node (node (lf 1728659) (lf 9150449846254446313516) (lf 1728659) (lf 1728659)) (node (lf 1482931) (lf 8117306060842591354894) (lf 1482931) (lf 1482931)) (lf 8121016361) (lf 3211615)) (node (node (lf 10537361549) (lf 12013649934) (lf 10537361549) (lf 10537361549)) (node (lf 16980123805) (lf 8707655924293503942688) (lf 16980123805) (lf 16980123805)) (lf 111830139851395718072385586) (lf 711652313336627224)) (node (node (lf 1017911383462019235) (lf 6493884492663606050824) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876623) (lf 8191345268403510935620) (lf 876623) (lf 876623)) (lf 14020102025499227619436) (lf 1135043454868357240))) (node (node (node (lf 1543577607) (lf 15435956326) (lf 1543577607) (lf 1543577607)) (node (lf 15906218125) (lf 7231862344203410636812) (lf 15906218125) (lf 15906218125)) (lf 14967038111) (lf 3195173)) (node (node (lf 954848893111255172) (lf 1144050653250650224) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1515687) (lf 130851414065166) (lf 1515687) (lf 1515687)) (lf 15906726115) (lf 3391859)) (node (node (lf 17044242358287) (lf 1112511164489383968) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575611) (lf 9445723845626832846880) (lf 12953575611) (lf 12953575611)) (lf 2007157) (lf 86870747643934)) (node (node (lf 125905424130181) (lf 5903651732698609958920) (lf 125905424130181) (lf 125905424130181)) (node (lf 14295916691) (lf 8707863122861712195676) (lf 14295916691) (lf 14295916691)) (lf 115457138711701987074490430) (lf 138548666662936))) (node (node (node (lf 10268778631) (lf 7895981166252251250712) (lf 10268778631) (lf 10268778631)) (node (lf 131404458745999) (lf 8191237151226128269324) (lf 131404458745999) (lf 131404458745999)) (lf 15369789603) (lf 3424565)) (node (node (lf 7895918115861830975622) (lf 1112518859460280328) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 8191147086930162090010) (lf 4362543145) (lf 4362543145)) (lf 13429788193594314358828) (lf 10201686040)) (node (node (lf 122606218076303) (lf 16577331248) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788228421268019740704) (lf 120957285662756) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16443416757) (lf 94567329038380)) (node (node (lf 15503581351) (lf 8191093033839028895752) (lf 15503581351) (lf 15503581351)) (lf 6376054867) (lf 70927023808625) (lf 105563719991326))))) (node (node (node (node (node (lf 155653) (lf 138549069316126) (lf 155653) (lf 155653)) (node (lf 2751766537) (lf 96766150443016) (lf 2751766537) (lf 2751766537)) (lf 8120885333) (lf 70926889525313)) (node (node (lf 1171595) (lf 1116976278525575192) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715618958) (lf 122055186694156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7315693637) (lf 3350935)) (node (node (lf 88520954929289) (lf 1152996279988445192) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 8191237158922709663770) (lf 12416622761) (lf 12416622761)) (lf 138554371817700) (lf 13087604776)) (node (node (lf 8191210140627843104918) (lf 16577495108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744817) (lf 8191345250811324891172) (lf 141300197744817) (lf 141300197744817)) (lf 2023655) (lf 1026927929504596020))) (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (node (lf 828759099802157192) (lf 8191345235418162102280) (lf 828759099802157192) (lf 828759099802157192)) (lf 14698569883) (lf 3547567)) (node (node (lf 9961593105864873598982) (lf 954855487496159272) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751783085) (lf 84671925010446) (lf 106114751783085) (lf 106114751783085)) (lf 1099008066820014244) (lf 3293515)) (node (node (lf 6862900449933387776138) (lf 1112511163147206668) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953542837) (lf 6493992592248802672672) (lf 12953542837) (lf 12953542837)) (lf 139654017630382) (lf 15436636262)) (node (node (lf 106113677910169) (lf 17181892736) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221260487139394) (lf 8191345257408394657840) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16980598971) (lf 125357412712548))) (node (node (node (lf 1122437) (lf 139650862661696) (lf 1122437) (lf 1122437)) (node (lf 59926672416781) (lf 8707556834106585333772) (lf 59926672416781) (lf 59926672416781)) (lf 16980353181) (lf 3244303)) (node (node (lf 14295474323) (lf 1116987273641852972) (lf 14295474323) (lf 14295474323)) (node (lf 1387172460663054386) (lf 8191147080333092323342) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 1621357445350457384) (lf 3195245)) (node (node (lf 10805813389) (lf 16577151002) (lf 10805813389) (lf 10805813389)) (node (lf 1135012671697354924) (lf 8191237162221244547104) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 2007219) (lf 954848892238331932)) (node (node (lf 55528894341157) (lf 8707493781512778776584) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925315) (lf 9445795923012080205892) (lf 1925315) (lf 1925315)) (lf 141304224653533) (lf 1144052852273938499))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 8781388846397831544844) (lf 61026184060943) (lf 61026184060943)) (lf 14967087265) (lf 3195179)) (node (node (lf 2080579607) (lf 806222407751811080) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 6493974574551758274586) (lf 1466519) (lf 1466519)) (lf 1941613) (lf 3375485)) (node (node (lf 88521357615255) (lf 12013830180) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 7231916400593078714404) (lf 12819325087) (lf 12819325087)) (lf 8389566517) (lf 878296496611885096)) (node (node (lf 8412526037914533249156) (lf 8191047997842755108872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1744981) (lf 9445795937305731367006) (lf 1744981) (lf 1744981)) (lf 140204578824383) (lf 95667980976156)))) (node (node (node (node (lf 286727) (lf 98967321215016) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 8781442887394336833544) (lf 97318121824421) (lf 97318121824421)) (lf 189124053729304) (lf 141304359002361)) (node (node (lf 147337511018500) (lf 756690506821730332) (lf 147337511018500) (lf 147337511018500)) (node (lf 62125695688749) (lf 8191345237617185357836) (lf 62125695688749) (lf 62125695688749)) (lf 130307497681093) (lf 3522881)) (node (node (lf 101715631349897) (lf 806232303625043980) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 129752707727386) (lf 12953526425) (lf 12953526425)) (lf 138554371768492) (lf 13087653934)) (node (node (lf 1318945) (lf 1112518863486812228) (lf 1318945) (lf 1318945)) (node (lf 12953460897) (lf 8707863092075386617892) (lf 12953460897) (lf 12953460897)) (lf 991289) (lf 1135009370007896122))) (node (node (node (lf 1597579) (lf 138550008840236) (lf 1597579) (lf 1597579)) (node (lf 1342130966965370924) (lf 8707863076682223829000) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 68725718605853) (lf 3227913)) (node (node (lf 95667109314694) (lf 1035920280788975656) (lf 95667109314694) (lf 95667109314694)) (node (lf 105564995961004) (lf 7231844330904412749838) (lf 105564995961004) (lf 105564995961004)) (lf 135255434215590) (lf 3178845)) (node (node (lf 1286173) (lf 1112519959240359948) (lf 1286173) (lf 1286173)) (node (lf 12550774941) (lf 8191093047033168429088) (lf 12550774941) (lf 12550774941)) (lf 8657969263) (lf 16644137080)) (node (node (lf 12953329821) (lf 1112518865231642718) (lf 12953329821) (lf 12953329821)) (node (lf 15369674949) (lf 8707863098672456384560) (lf 15369674949) (lf 15369674949)) (lf 16846250171) (lf 126456924340326))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 6493974566855176880140) (lf 130304007577765) (lf 130304007577765)) (lf 12913288357382577635406) (lf 3162395)) (node (node (lf 14295474329) (lf 1117010363386036310) (lf 14295474329) (lf 14295474329)) (node (lf 12416622757) (lf 107761669537806) (lf 12416622757) (lf 12416622757)) (lf 7315742819) (lf 3342701)) (node (node (lf 1286285) (lf 882793495881351200) (lf 1286285) (lf 1286285)) (node (lf 1135012671294636188) (lf 122056528871456) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 2056419) (lf 774706006654812190)) (node (node (lf 88255274414894044026257412) (lf 6493893499862860808200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128657491771530) (lf 130856648556636) (lf 128657491771530) (lf 128657491771530)) (lf 16980549853) (lf 94568200896536))) (node (node (node (lf 9740061028098481635332) (lf 8486204919017992585240) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122137102) (lf 8117360102938608271372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 2105565) (lf 3440943)) (node (node (lf 10268893319) (lf 1112496869227397128) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 6493992588950267789338) (lf 1368215) (lf 1368215)) (lf 62129722662957) (lf 3359103)) (node (node (lf 88521357582479) (lf 999897534573559844) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 8707655926492527198244) (lf 17114325151) (lf 17114325151)) (lf 16712114389) (lf 1035935127954047016)) (node (node (lf 11342766243) (lf 7231844327605877866504) (lf 11342766243) (lf 11342766243)) (lf 14832804051) (lf 9445881521099733975230) (lf 125354795368476)))) (node (node (node (node (lf 548899) (lf 125355600674856) (lf 548899) (lf 548899)) (node (lf 97318121808009) (lf 8707745983091911983112) (lf 97318121808009) (lf 97318121808009)) (lf 6376087579) (lf 17249067201)) (node (node (lf 85771370446980) (lf 774704905331245084) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416605737) (lf 8707863078881247084556) (lf 35737416605737) (lf 35737416605737)) (lf 134706081079461) (lf 3227973)) (node (node (lf 10404224882845128286226) (lf 1112485874379390988) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622809) (lf 8707854079378573721626) (lf 16711622809) (lf 16711622809)) (lf 69826438324327) (lf 12886040640)) (node (node (lf 1297054836638056472) (lf 16577691740) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 141300197695665) (lf 8191237171017337569328) (lf 141300197695665) (lf 141300197695665)) (lf 136905708437688) (lf 1116998270033264704))) (node (node (node (lf 7158066364012550996100) (lf 138550143057966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288703013) (lf 9445795890026731372552) (lf 3288703013) (lf 3288703013)) (lf 1567320846287716380) (lf 3178765)) (node (node (lf 5570256915) (lf 7895990184446622285868) (lf 5570256915) (lf 5570256915)) (node (lf 483379) (lf 6493992582353198022670) (lf 483379) (lf 483379)) (lf 6913040425) (lf 3293533)) (node (node (lf 51129505521677) (lf 792711607729127438) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980123829) (lf 96767761055776) (lf 16980123829) (lf 16980123829)) (lf 7584194609) (lf 16913031292)) (node (node (lf 303139) (lf 5239505895649074839560) (lf 303139) (lf 303139)) (node (lf 1613961) (lf 129755526299716) (lf 1613961) (lf 1613961)) (lf 68727732019293) (lf 136352529055856))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 8707583855704349605900) (lf 11611185293) (lf 11611185293)) (lf 17114587355) (lf 3211553)) (node (node (lf 12147990661) (lf 1135032458745348196) (lf 12147990661) (lf 12147990661)) (node (lf 93696104730989123072213014) (lf 120955809267726) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 909419) (lf 3309935)) (node (node (lf 18144022454287) (lf 990890335050367008) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592287) (lf 8191345248612301635616) (lf 4362592287) (lf 4362592287)) (lf 1859763) (lf 864777999202385950)) (node (node (lf 125905424130211) (lf 8707502788712033533960) (lf 125905424130211) (lf 125905424130211)) (node (lf 1504262754990153742) (lf 140752387571806) (lf 1504262754990153742) (lf 1504262754990153742)) (lf 70927023726687) (lf 126454038577176))) (node (node (node (lf 1188972293469052934) (lf 9150341748868272947224) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131404458762415) (lf 9445525676248111906828) (lf 131404458762415) (lf 131404458762415)) (lf 140752388325536) (lf 3309873)) (node (node (lf 10671546503) (lf 1112511162878771208) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 7231916395095520575514) (lf 4362543157) (lf 4362543157)) (lf 13429734148749317144620) (lf 3211649)) (node (node (lf 87421577519247) (lf 11811577904) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705568816) (lf 8191237164420267802660) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16980549813) (lf 783720902490964012)) (node (node (lf 11745419427) (lf 6493992579054663139336) (lf 11745419427) (lf 11745419427)) (lf 16443482325) (lf 70927023841401) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 138549740404776) (lf 1335429) (lf 1335429)) (node (lf 828759099802173604) (lf 122054918258696) (lf 828759099802173604) (lf 828759099802173604)) (lf 14832853147) (lf 17249018049)) (node (node (lf 1215997190170861574) (lf 1116978477548830748) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11216124826914795126824) (lf 9445795892225754628108) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1099008066820260004) (lf 3162443)) (node (node (lf 120407194837147) (lf 16577036300) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 8781650062872800903194) (lf 12819325083) (lf 12819325083)) (lf 140203773452463) (lf 14362894422)) (node (node (lf 1297071879269613592) (lf 15973376110) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1614019) (lf 122057602613296) (lf 1614019) (lf 1614019)) (lf 8523833403) (lf 1144019867797536832))) (node (node (node (lf 2483134469) (lf 117660629778496) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 6493947545257412608012) (lf 7315234853) (lf 7315234853)) (lf 16980353243) (lf 3293453)) (node (node (lf 10537345171) (lf 7896161321232462676012) (lf 10537345171) (lf 10537345171)) (node (lf 1532083) (lf 8707601871202370748430) (lf 1532083) (lf 1532083)) (lf 8121098341) (lf 3277151)) (node (node (lf 1286299) (lf 9530433550) (lf 1286299) (lf 1286299)) (node (lf 12148121757) (lf 8781442900588476366880) (lf 12148121757) (lf 12148121757)) (lf 2023669) (lf 1035935126880305176)) (node (node (lf 1351717) (lf 7231754255613330292744) (lf 1351717) (lf 1351717)) (node (lf 876611) (lf 8707854102468317904964) (lf 876611) (lf 876611)) (lf 139105067180253) (lf 1135043458626453624))) (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693858444) (lf 90169349013516) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 17114587295) (lf 3227941)) (node (node (lf 954862087519273106) (lf 1144052852273938544) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1515671) (lf 140747018862606) (lf 1515671) (lf 1515671)) (lf 16846266603) (lf 3252619)) (node (node (lf 34636696870927) (lf 1112518861070893088) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575599) (lf 8707863089876363362336) (lf 12953575599) (lf 12953575599)) (lf 8389599349) (lf 1116979578335592478)) (node (node (lf 125906229436549) (lf 6493947543058389352456) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698602707) (lf 8781650099156684619868) (lf 14698602707) (lf 14698602707)) (lf 141304358985967) (lf 139648178307096))) (node (node (node (lf 10268778629) (lf 774702706307989528) (lf 10268778629) (lf 10268778629)) (node (lf 855780697969049742) (lf 8707745985290935238668) (lf 855780697969049742) (lf 855780697969049742)) (lf 15772475619) (lf 3522869)) (node (node (lf 1253401) (lf 1071955126732570632) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 8707655920994969059354) (lf 4362543129) (lf 4362543129)) (lf 139104127639781) (lf 10470121500)) (node (node (lf 122606218043535) (lf 1112510066051481648) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575601) (lf 122056797306916) (lf 12953575601) (lf 12953575601)) (lf 1040503) (lf 94565516730412)) (node (node (lf 15503515783) (lf 8707601867903835865096) (lf 15503515783) (lf 15503515783)) (lf 135254830145746) (lf 70927023808577) (lf 116558836432926))))) (node (node (node (node (node (lf 286725) (lf 139648580960286) (lf 286725) (lf 286725)) (node (lf 3825606697) (lf 8117360100739585015816) (lf 3825606697) (lf 3825606697)) (lf 5839167513) (lf 70926621089857)) (node (node (lf 1269899) (lf 1143997876692451352) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 129751768203276) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7315693605) (lf 3375425)) (node (node (lf 10805780617) (lf 1153057303420731400) (lf 10805780617) (lf 10805780617)) (node (lf 12416622745) (lf 9445615755937240875034) (lf 12416622745) (lf 12416622745)) (lf 130307833233580) (lf 11543863340)) (node (node (lf 8191210140627843104910) (lf 990899682174271556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526449) (lf 8707854084876131860516) (lf 12953526449) (lf 12953526449)) (lf 2023639) (lf 107214464221236))) (node (node (node (lf 1597575) (lf 125355869110316) (lf 1597575) (lf 1597575)) (node (lf 3959808045) (lf 8707854069482969071624) (lf 3959808045) (lf 3959808045)) (lf 16846119067) (lf 3383707)) (node (node (lf 96217938911367) (lf 8486529186987256873000) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783081) (lf 8191048001141289992206) (lf 106114751783081) (lf 106114751783081)) (lf 7449927719) (lf 3342667)) (node (node (lf 8043492070650799079562) (lf 1062947927746248716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953542813) (lf 7231862355198526914592) (lf 12953542813) (lf 12953542813)) (lf 7584211053) (lf 1138800)) (node (node (lf 10805829785) (lf 1112511168515915868) (lf 10805829785) (lf 10805829785)) (node (lf 1459212463387459588) (lf 8707854091473201627184) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 17114816747) (lf 1117018065000661092))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 8781343810401557757964) (lf 59926403915789) (lf 59926403915789)) (lf 1135028616763703452) (lf 3260687)) (node (node (lf 14295670931) (lf 9372062976718496792620) (lf 14295670931) (lf 14295670931)) (node (lf 11363716797751741530148) (lf 8707655914397899292686) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1621361844068057128) (lf 3244397)) (node (node (lf 1319069) (lf 1153057304628690970) (lf 1319069) (lf 1319069)) (node (lf 1135012671697354908) (lf 8707745996286051516448) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 2056439) (lf 963856091493089308)) (node (node (lf 88253503491431971867082756) (lf 8781280757807751200776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1925339) (lf 9445804930211334963268) (lf 1925339) (lf 1925339)) (lf 17249050861) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 139654620758136) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 9445471633052583362572) (lf 3154436111) (lf 3154436111)) (lf 2105567) (lf 3244331)) (node (node (lf 5838675991) (lf 1112467182413004808) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 87971265249306) (lf 1564839) (lf 1564839)) (lf 62129722712165) (lf 3391869)) (node (node (lf 88521357615247) (lf 16577232932) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 96768029491236) (lf 17114325179) (lf 17114325179)) (lf 7852564533) (lf 783718703467708456)) (node (node (lf 8412526040113556504708) (lf 8707556831907562078216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6241820755) (lf 9445804944504986124382) (lf 6241820755) (lf 6241820755)) (lf 140203773386943) (lf 105563585773596)))) (node (node (node (node (lf 548871) (lf 105564391079976) (lf 548871) (lf 548871)) (node (lf 92919941079177) (lf 107761266884616) (lf 92919941079177) (lf 92919941079177)) (lf 1794139) (lf 17249067261)) (node (node (lf 147337511141389) (lf 9150341751067296202780) (lf 147337511141389) (lf 147337511141389)) (node (lf 35737416622121) (lf 8707854071681992327180) (lf 35737416622121) (lf 35737416622121)) (lf 130307497681061) (lf 3547567)) (node (node (lf 828750302635278472) (lf 1112477078286237708) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 130852219371546) (lf 16711688377) (lf 16711688377)) (lf 1957999) (lf 12080734260)) (node (node (lf 35736342749213) (lf 1153029268759904324) (lf 35736342749213) (lf 35736342749213)) (node (lf 17248559281) (lf 9445732855025110859812) (lf 17248559281) (lf 17248559281)) (lf 140754200477940) (lf 1035935129564659776))) (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (node (lf 1342130966965354530) (lf 8781650052977196253192) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 68725718556701) (lf 3260681)) (node (node (lf 95668115988618) (lf 9150620980841263448104) (lf 95668115988618) (lf 95668115988618)) (node (lf 105564995961000) (lf 87970459942926) (lf 105564995961000) (lf 105564995961000)) (lf 135255904018598) (lf 3195229)) (node (node (lf 18143888236557) (lf 1153019920293822476) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980074669) (lf 8707601881097975398432) (lf 16980074669) (lf 16980074669)) (lf 7584210993) (lf 16643981379)) (node (node (lf 12953329817) (lf 1071986465699643500) (lf 12953329817) (lf 12953329817)) (node (lf 14295801989) (lf 9445732861622180626480) (lf 14295801989) (lf 14295801989)) (lf 16846119099) (lf 1117019164512288870))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 7231844329804901122060) (lf 11879686285) (lf 11879686285)) (lf 12913148743045081579550) (lf 3195163)) (node (node (lf 12147957893) (lf 1035953266137808996) (lf 12147957893) (lf 12147957893)) (node (lf 1482917) (lf 8191237152325639897102) (lf 1482917) (lf 1482917)) (lf 893035) (lf 3211631)) (node (node (lf 14832345229) (lf 1112496870838009888) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 129753110380576) (lf 1564735) (lf 1564735)) (lf 2056403) (lf 783713205909569566)) (node (node (lf 88255274414894044227608580) (lf 78074452492296) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449862223) (lf 140752253354076) (lf 7449862223) (lf 7449862223)) (lf 16980484317) (lf 105563317338136))) (node (node (node (lf 1188963496369373188) (lf 702645112269930520) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318524477583) (lf 8191147079233580695564) (lf 97318524477583) (lf 97318524477583)) (lf 1810593) (lf 3178801)) (node (node (lf 14429659287) (lf 12013600776) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 90170288537626) (lf 2023591) (lf 2023591)) (lf 68727060930605) (lf 3383707)) (node (node (lf 105014166282383) (lf 1112511164757819428) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 8781442902787499622436) (lf 1581121) (lf 1581121)) (lf 16712114357) (lf 92368305782824)) (node (node (lf 11745435815) (lf 87970057289736) (lf 11745435815) (lf 11745435815)) (lf 14295916741) (lf 9445881518900173848766) (lf 126454307012636)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 8781532959386884407304) (lf 101716168319113) (lf 101716168319113)) (lf 14967087323) (lf 17249050873)) (node (node (lf 94567463469188) (lf 9150359765465805717532) (lf 94567463469188) (lf 94567463469188)) (node (lf 62125695672361) (lf 8781650055176219508748) (lf 62125695672361) (lf 62125695672361)) (lf 130307497435301) (lf 3260741)) (node (node (lf 10404368998033204142098) (lf 882803942651101196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9150449853405299277976) (lf 8781641055673546145818) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 110620845065368920025317422) (lf 13087801408)) (node (node (lf 10625612834976808796184) (lf 14899634270) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602264933327044768) (lf 8707746005082144538672) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140754200477880) (lf 1116999922857476160))) (node (node (node (lf 872488965) (lf 12080513076) (lf 872488965) (lf 872488965)) (node (lf 3288702989) (lf 9445804897225986129928) (lf 3288702989) (lf 3288702989)) (lf 12839492372788973043740) (lf 3195149)) (node (node (lf 1237139) (lf 9150368781461153497132) (lf 1237139) (lf 1237139)) (node (lf 417827) (lf 7231862345302922264590) (lf 417827) (lf 417827)) (lf 8121098343) (lf 3342685)) (node (node (lf 10805813403) (lf 882783596854009870) (lf 10805813403) (lf 10805813403)) (node (lf 12953428125) (lf 8117360113933724549152) (lf 12953428125) (lf 12953428125)) (lf 70926084186161) (lf 17046790270)) (node (node (lf 11208532131) (lf 5682227753418909384712) (lf 11208532131) (lf 11208532131)) (node (lf 1605768) (lf 130855037943876) (lf 1605768) (lf 1605768)) (lf 70926889492573) (lf 138551552344176))) (node (node (node (lf 1105927) (lf 15301738596) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 9445453618654073847820) (lf 15906218149) (lf 15906218149)) (lf 14967070879) (lf 3244321)) (node (node (lf 14295670941) (lf 1117019159479058534) (lf 14295670941) (lf 14295670941)) (node (lf 1515699) (lf 122055320911886) (lf 1515699) (lf 1515699)) (lf 876643) (lf 3342703)) (node (node (lf 52229017165851) (lf 1112510064977739808) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523358271) (lf 8707854082677108604960) (lf 8523358271) (lf 8523358271)) (lf 1728691) (lf 954849991749959710)) (node (node (lf 125906229436579) (lf 8781289765007005958152) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430150867) (lf 130857722298476) (lf 14430150867) (lf 14430150867)) (lf 115457138711704186634747966) (lf 10201464856))) (node (node (node (lf 1188972293469052932) (lf 6420241640352802766872) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 131403519221903) (lf 107761535320076) (lf 131403519221903) (lf 131403519221903)) (lf 15504023779) (lf 3375413)) (node (node (lf 14429708439) (lf 1062947927477813256) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 96767358402586) (lf 3825639465) (lf 3825639465)) (lf 13429788193594314407980) (lf 3309953)) (node (node (lf 122606218076311) (lf 12013928496) (lf 122606218076311) (lf 122606218076311)) (node (lf 11806492703664705568800) (lf 8707745998485074772004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16443547861) (lf 878300894926897196)) (node (node (lf 15503515811) (lf 7231862342004387381256) (lf 15503515811) (lf 15503515811)) (lf 16443416773) (lf 70927023841393) (lf 92369580261406)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 129751499767816) (lf 792726454291169416) (lf 792726454291169416)) (lf 14967070931) (lf 1157564759124410560)) (node (node (lf 1216014782356905990) (lf 1026907583976079390) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124835161333678124) (lf 9445804899425009385484) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1062975421309026468) (lf 3195211)) (node (node (lf 120409073885339) (lf 990890333708189708) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845889723) (lf 8781713113267584204826) (lf 16845889723) (lf 16845889723)) (lf 139654017663206) (lf 15301959780)) (node (node (lf 88521357631641) (lf 15972884590) (lf 88521357631641) (lf 88521357631641)) (node (lf 1728707) (lf 129754184122416) (lf 1728707) (lf 1728707)) (lf 17114833147) (lf 1035945575126450262))) (node (node (node (lf 4630618117) (lf 12885819456) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 7231817308207136849932) (lf 7315234829) (lf 7315234829)) (lf 139103053766869) (lf 3326221)) (node (node (lf 12147957907) (lf 9150539918246993887276) (lf 12147957907) (lf 12147957907)) (node (lf 1466531) (lf 7231916388498450808846) (lf 1466531) (lf 1466531)) (lf 7584129065) (lf 3318163)) (node (node (lf 14832345243) (lf 16577052686) (lf 14832345243) (lf 14832345243)) (node (lf 16980025517) (lf 9445525687243228184608) (lf 16980025517) (lf 16980025517)) (lf 2056437) (lf 83572212760600)) (node (node (lf 29140078370853) (lf 76974940848136) (lf 29140078370853) (lf 29140078370853)) (node (lf 876635) (lf 8781641078763290329156) (lf 876635) (lf 876635)) (lf 16980599021) (lf 1144050654123114616))) (node (node (node (lf 9597689991) (lf 16643981424) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 8117306059743079727116) (lf 1433647) (lf 1433647)) (lf 1144036915530088606) (lf 3309861)) (node (node (lf 954862087250788484) (lf 9372081032898448162936) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2023609) (lf 8707854072781503954958) (lf 2023609) (lf 2023609)) (lf 16040943843) (lf 3449251)) (node (node (lf 52228882915343) (lf 1153019921635999776) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 8781713116566119088160) (lf 12953575583) (lf 12953575583)) (lf 8121131093) (lf 1134993976845107230)) (node (node (lf 6641602578041397330052) (lf 7231817306008113594376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430134419) (lf 8781713149551467921500) (lf 14430134419) (lf 14430134419)) (lf 141304358887647) (lf 86871887822876))) (node (node (node (lf 11342651529) (lf 9150359763266782461976) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176731410598) (lf 8781532961585907662860) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 15504007331) (lf 3359031)) (node (node (lf 2214797321) (lf 1112519958971924488) (lf 2214797321) (lf 2214797321)) (node (lf 8120705081) (lf 9445525683944693301274) (lf 8120705081) (lf 8120705081)) (lf 130307900350637) (lf 13087506460)) (node (node (lf 122608365592719) (lf 1153018270220443696) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575585) (lf 129753378816036) (lf 12953575585) (lf 12953575585)) (lf 974951) (lf 107213927350316)) (node (node (lf 1384489) (lf 8781388844198808289288) (lf 1384489) (lf 1384489)) (lf 1108007568553951382) (lf 70927023743041) (lf 117658348077086))))) (node (node (node (node (node (lf 548869) (lf 94569274638376) (lf 548869) (lf 548869)) (node (lf 3288670217) (lf 8191147077034557440008) (lf 3288670217) (lf 3288670217)) (lf 8120885273) (lf 14167680482238421467248)) (node (node (lf 1155085) (lf 6346436651858344083484) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 130851279847436) (lf 1450033) (lf 1450033)) (lf 6778560549) (lf 3408193)) (node (node (lf 12416458905) (lf 806229005090111500) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 120956614574106) (lf 16711622837) (lf 16711622837)) (lf 138554371817644) (lf 13087637548)) (node (node (lf 8191210140627843072142) (lf 999906881429028932) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526433) (lf 8781641061171104284708) (lf 12953526433) (lf 12953526433)) (lf 991349) (lf 864793392365174842))) (node (node (node (lf 1204363) (lf 11543642156) (lf 1204363) (lf 1204363)) (node (lf 1342104577880981538) (lf 8781641045777941495816) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 9224371956933029675162) (lf 3178761)) (node (node (lf 783713206178758790) (lf 1026913081534218280) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 6051252710184853962766) (lf 864788446912544936) (lf 864788446912544936)) (lf 135255904018658) (lf 3359055)) (node (node (lf 8043618171440365453450) (lf 1112518859728715788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123835) (lf 90170691190816) (lf 16980123835) (lf 16980123835)) (lf 70926084202605) (lf 917571)) (node (node (lf 12953329823) (lf 1062970470351863900) (lf 12953329823) (lf 12953329823)) (node (lf 1459221259480481796) (lf 8781641067768174051376) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17114816731) (lf 1135032463510175844))) (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (node (lf 11879686309) (lf 9445426597056309575692) (lf 11879686309) (lf 11879686309)) (lf 1826911) (lf 3293455)) (node (node (lf 10537345157) (lf 1116998268758130752) (lf 10537345157) (lf 10537345157)) (node (lf 12416622757) (lf 8781442890692871716878) (lf 12416622757) (lf 12416622757)) (lf 1925227) (lf 3260781)) (node (node (lf 10805813389) (lf 882793492458659872) (lf 10805813389) (lf 10805813389)) (node (lf 1135012671697289372) (lf 9445615759235775758368) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 2023651) (lf 1116978478823964700)) (node (node (lf 88255274378863047984037892) (lf 9445363544462503018504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794187) (lf 122060555403356) (lf 1794187) (lf 1794187)) (lf 139104664527069) (lf 86871619387416))) (node (node (node (lf 747680011046158471) (lf 139654889193596) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 4228243471) (lf 7231916387398939181068) (lf 4228243471) (lf 4228243471)) (lf 1826977) (lf 3309867)) (node (node (lf 10268893331) (lf 1112479277041090568) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 8707583863400931000346) (lf 1564823) (lf 1564823)) (lf 68727060930667) (lf 3416479)) (node (node (lf 105014166282395) (lf 990890335318802468) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819226783) (lf 8117360116132747804708) (lf 12819226783) (lf 12819226783)) (lf 16980582645) (lf 878300894658461736)) (node (node (lf 8412526040113757855876) (lf 8781343808202534502408) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6241820741) (lf 9445881521099734106334) (lf 116558702215196)))) (node (node (node (node (lf 286739) (lf 116559507521576) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 8117450172732132589576) (lf 97318121824393) (lf 97318121824393)) (lf 6376104027) (lf 141304359002305)) (node (node (lf 1206988891270258692) (lf 6420241642551826022428) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 62125695688745) (lf 8781641047976964751372) (lf 62125695688745) (lf 62125695688745)) (lf 125909316706469) (lf 3178821)) (node (node (lf 32437673631771) (lf 806234502648332300) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 140747824168986) (lf 12416524441) (lf 12416524441)) (lf 69826572574823) (lf 12483387450)) (node (node (lf 35736342749209) (lf 1153057307447263300) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559265) (lf 9445804912619148918820) (lf 17248559265) (lf 17248559265)) (lf 1153058410315284664) (lf 105562445316160))) (node (node (node (lf 1597587) (lf 105564793733166) (lf 1597587) (lf 1597587)) (node (lf 1342130966965370914) (lf 9445732839631948070920) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1567320846287716436) (lf 3293449)) (node (node (lf 783713206178758790) (lf 1116985074618597416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995944616) (lf 8117288046444081840142) (lf 105564995944616) (lf 105564995944616)) (lf 7584145509) (lf 3244381)) (node (node (lf 51129505521691) (lf 1153057303689166860) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953493677) (lf 9445471644047699640352) (lf 12953493677) (lf 12953493677)) (lf 70926084202545) (lf 16644595832)) (node (node (lf 864779649745649816) (lf 1112519965682810988) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15369543813) (lf 120959433146436) (lf 15369543813) (lf 15369543813)) (lf 9372081034554964132026) (lf 1144040762276560998))) (node (node (node (lf 1351813) (lf 14362214486) (lf 1351813) (lf 1351813)) (node (lf 15906250925) (lf 87970325725196) (lf 15906250925) (lf 15906250925)) (lf 12913288357382577635358) (lf 3326235)) (node (node (lf 14295441541) (lf 9150621013826612281444) (lf 14295441541) (lf 14295441541)) (node (lf 16443154597) (lf 8707745986390446866446) (lf 16443154597) (lf 16443154597)) (lf 7449960547) (lf 3260783)) (node (node (lf 1810589) (lf 12013797408) (lf 1810589) (lf 1810589)) (node (lf 4362592315) (lf 130852622024736) (lf 4362592315) (lf 4362592315)) (lf 2056371) (lf 810734803673841694)) (node (node (lf 95119098552483) (lf 8117206978352254140424) (lf 95119098552483) (lf 95119098552483)) (node (lf 6375989263) (lf 129757271130206) (lf 6375989263) (lf 6375989263)) (lf 9445872513900345131228) (lf 116558433779736))) (node (node (node (lf 1188972292462395396) (lf 8486258962213521129496) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131403519221927) (lf 8707655913298387664908) (lf 131403519221927) (lf 131403519221927)) (lf 17248788641) (lf 3211569)) (node (node (lf 10671546515) (lf 16577003528) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 8707601877799440515098) (lf 2023575) (lf 2023575)) (lf 68726792429613) (lf 3441023)) (node (node (lf 122606352326799) (lf 1062947929356861476) (lf 122606352326799) (lf 122606352326799)) (node (lf 35737953509409) (lf 107763145932836) (lf 35737953509409) (lf 35737953509409)) (lf 16980549861) (lf 92366493474856)) (node (node (lf 11342766215) (lf 8117288043145546956808) (lf 11342766215) (lf 11342766215)) (lf 134705007206597) (lf 9408965512754617893054) (lf 10469900316)))) (node (node (node (node (lf 1138821) (lf 11275206696) (lf 1138821) (lf 1138821)) (node (lf 101716705222793) (lf 9445615746041636225032) (lf 101716705222793) (lf 101716705222793)) (lf 14832853203) (lf 141304224751809)) (node (node (lf 94568470126730) (lf 1026906484464451612) (lf 94568470126730) (lf 94568470126730)) (node (lf 62126769446957) (lf 9445732841830971326476) (lf 62126769446957) (lf 62126769446957)) (lf 134705543946405) (lf 3293509)) (node (node (lf 10404369013426501156891) (lf 1112496869495832588) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1531963) (lf 9445723842328297963546) (lf 1531963) (lf 1531963)) (lf 110621361578709332567638062) (lf 14228676692)) (node (node (lf 1297071879269629980) (lf 16577822828) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 565315) (lf 9445615768031868780592) (lf 565315) (lf 565315)) (lf 8523849851) (lf 1135012668542779456))) (node (node (node (lf 2483101701) (lf 136351925076026) (lf 2483101701) (lf 2483101701)) (node (lf 7315267629) (lf 6493893502061884063756) (lf 7315267629) (lf 7315267629)) (lf 1567320846287667228) (lf 3244301)) (node (node (lf 1269907) (lf 7896071249239915102252) (lf 1269907) (lf 1269907)) (node (lf 417811) (lf 90169483231246) (lf 417811) (lf 417811)) (lf 7584145449) (lf 3162463)) (node (node (lf 10805813403) (lf 9529876494) (lf 10805813403) (lf 10805813403)) (node (lf 16980123821) (lf 8191147090228696973344) (lf 16980123821) (lf 16980123821)) (lf 8657969201) (lf 17047249022)) (node (node (lf 15235063971) (lf 6051162634893771505672) (lf 15235063971) (lf 15235063971)) (node (lf 745551) (lf 140750642741316) (lf 745551) (lf 745551)) (lf 68727329366109) (lf 139651063988336))) (node (node (node (lf 1006706695) (lf 136354743648356) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 6493992581253686394892) (lf 130303739076749) (lf 130303739076749)) (lf 17114587351) (lf 3277089)) (node (node (lf 810733705035399300) (lf 1135043453861691504) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564857) (lf 129751902421006) (lf 1564857) (lf 1564857)) (lf 16040960235) (lf 3359091)) (node (node (lf 52229017165839) (lf 999897534305124384) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 8781641058972081029152) (lf 4228341807) (lf 4228341807)) (lf 9224480056518695862450) (lf 1026907585788018718)) (node (node (lf 125905692598437) (lf 9445372551661757775880) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698586323) (lf 140753327095916) (lf 14698586323) (lf 14698586323)) (lf 115457138711704186634616894) (lf 136349643374616))) (node (node (node (lf 92919001325703) (lf 7822194189957278826520) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 8117450174931155845132) (lf 131403384938639) (lf 131403384938639)) (lf 15772459235) (lf 3391797)) (node (node (lf 14429642887) (lf 1062924286836965384) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 8117360110635189665818) (lf 3825639449) (lf 3825639449)) (lf 13429788191944845590572) (lf 94567328669740)) (node (node (lf 105014032031887) (lf 11812134960) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705503264) (lf 9445615761434799013924) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 16443547829) (lf 1026927928967725100)) (node (node (lf 11745419399) (lf 90169080578056) (lf 11745419399) (lf 11745419399)) (lf 1098999269653364932) (lf 70927023841345) (lf 95668115193886)))) (node (node (node (node (lf 1138823) (lf 95669054717996) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 130851011411976) (lf 828755251310133384) (lf 828755251310133384)) (lf 16846151899) (lf 3252619)) (node (node (lf 1216014783430647814) (lf 1116979577060458526) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11216124835161333661736) (lf 6493947546356924235790) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1099004218327990436) (lf 3244363)) (node (node (lf 120407194820755) (lf 1112510063635562508) (lf 120407194820755) (lf 120407194820755)) (node (lf 16845856923) (lf 9445795899922336022554) (lf 16845856923) (lf 16845856923)) (lf 131407344877742) (lf 15302418532)) (node (node (lf 106113677910173) (lf 16577839214) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 130853695766576) (lf 1859779) (lf 1859779)) (lf 16980599019) (lf 117660831318102))) (node (node (node (lf 4630814725) (lf 136352327729216) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 84671790792716) (lf 26941055082509) (lf 26941055082509)) (lf 16980353237) (lf 3162383)) (node (node (lf 14295441555) (lf 963864885774172204) (lf 14295441555) (lf 14295441555)) (node (lf 1466515) (lf 96766553096206) (lf 1466515) (lf 1466515)) (lf 8120999977) (lf 3309929)) (node (node (lf 10537361549) (lf 806234503587856410) (lf 10537361549) (lf 10537361549)) (node (lf 16979959965) (lf 107762877497376) (lf 16979959965) (lf 16979959965)) (lf 2007267) (lf 107212585173016)) (node (node (lf 55528357437477) (lf 8117197971152999383048) (lf 55528357437477) (lf 55528357437477)) (node (lf 1486246157188972610) (lf 9445723865418042146884) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16980599005) (lf 1144050653250650179))) (node (node (node (lf 10134560903) (lf 16912449648) (lf 10134560903) (lf 10134560903)) (node (lf 3288719375) (lf 8191093036038052151308) (lf 3288719375) (lf 3288719375)) (lf 1827037) (lf 3326245)) (node (node (lf 954862087519223940) (lf 806221308240166920) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564851) (lf 9445795893325266255886) (lf 1564851) (lf 1564851)) (lf 16846282987) (lf 3187075)) (node (node (lf 52228882882575) (lf 1153057305031344160) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 9445795903220870905888) (lf 17114341567) (lf 17114341567)) (lf 8389566565) (lf 1144001176099864606)) (node (node (lf 8412526040113757855906) (lf 84671522357256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698569875) (lf 9445795936206219739228) (lf 14698569875) (lf 14698569875)) (lf 141304358887615) (lf 92369446043676))) (node (node (node (lf 756688309476966532) (lf 1035911484695953432) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071953480082833550) (lf 9445615748240659480588) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 15772442787) (lf 3408183)) (node (node (lf 10805780631) (lf 1152996279987888136) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 107762474844186) (lf 8120639513) (lf 8120639513)) (lf 139104127639725) (lf 10604339230)) (node (node (lf 7010483411371519295630) (lf 1153018270221000752) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17248559295) (lf 130852890460196) (lf 17248559295) (lf 17248559295)) (lf 2040055) (lf 1135014320024813612)) (node (node (lf 26940786647049) (lf 9445471630853560107016) (lf 26940786647049) (lf 26940786647049)) (lf 135254360342678) (lf 70926889590897) (lf 10604118046))))))
set_option maxRecDepth 524288 in
private def p24965 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2403f417f82fe0bfc00b8027069a1bec2c78731087e0ccc06f434d82fe0bfc19c8730831f1b84361417f85fe1cc40bf818f010a062c041818108b21a34377834d01ca185439587190df10d362f88c87191d05fe3778735031e062c042808301d205fc1b1870f0b3615ec17f8731069a0ba40c084470aba03942eb84610dd6163c37686fb0d0a1a422aec5f1064a323a17bc085010632720c7c6ef0aba1c4c07282ff078e1a2c17b845d0e6a17ec2c2818f0e560c94398468b8ebe1d742fd875b0afe0c940c7455d8e1a063c2f882ff0316119423582f70b1e1a2c3ae85d90e8218543ad80cb01921d543a783730aba19de33b82c28ddf062c63a86ef031631d417f87390c1a119417b875c8e730bfc39880e50b020c9463f872a8ddf063c38943258626301a17fc32505fe1c4a340caeb092a1422192c6ef03161ce4340832505ed1c662038718864b117c2c787090df60cd41928705044a1c3a340c6810dfd1ce6041835b18ed1c363a9846505ed1bbe340846505ee1bfa2c7c0850102163c51d86dd82662bda340c18b010a020c0c08465031631d417f85b101ca1a04633878e8d1b021404182db05ae05fa340c085010632aa17fc68101ca17dc17f818b18ea1cd217fc68101ca180c17f87588d030bfc0c58085010617c423281810bb2156c3af868106e61a2e042808308ca060417982fd05f61d3c3ad87390ada128a340c5970af602140c5808308ca06042ec85f10d0a1bb437585d50a1a09fc3a685110eb1156e2ec85f10102061430887510eb21d6c2cc82fd0ab60dcc345868d0dd216e426084bb09c613b43a487570e96075c12d45d9869e0d543a881850ebd163e096812f14d50de637686ea85ff0bdc23280e50c061c9217bc08501060bdc57c815315850bde042808302aa055c54f42678afe0c442c742658826057408a415b85ce0e520accc9f011503960418ac912fe25f404281590dfe056c384826704ca09a41bc86fb034231d40c08735088e11642ec87190dd61bbc37686dd0d0a1a0434886f901ca0b4c17f82f70e561b5c3864691810a020c07480c902fe1c341ae8be70e250de60428afd010229cc0968131167a11b45d441e98dc21a420adc1590dfe021457e808114e6020c1b3827b05d605fc0c481a108c6326437d4159810a2bf40418ac902ba2eb40a98b3d02b2056c4bf808114e625f42318ba902621bec0d481ab0df21c4c17d83790d121a1436e86ed0d021bac16981e904ca1c2413f827b0a1a0da42ec873499570d741ca82db02fd32a65f88632994f0e5c650c03d19420222652c3d507fd328e1cb808b19430e9464fc63d0d061a6264ec36704f60bac0bf4c9b97ea028264cc1311751325e63a86fe992b1a2c34686e8831f1bfc0c786f88cf31b7433c4c9383da09ec16b821a98f71bec63d86fe93b304c44ec4c918ae6037a647c7130e5617ec39a41f183e212aa646c35b191707b4152827a991315fc2c74c878afe301a642c35d0729320e0f68284990315fc1888c068cf70da428f418586ca0612311c6230cf50b0e15882c298ff1c4c302872498fb16042ce85e698f706343894c798e6218043894c77872a0b6413d4c75810a020c22d8180830b021415d85a9064106060c082e7030931ce0c98c718c6a31be37086528daf15fc2b683070b1d189631286d70a7131b623a84aa8cef1a1c373867698d716a42f5467d8c4a19f41694c698a9e0bc2633cc670c0617d43cd4c678f2e17f43e047bd8b46173a3dcc239047629ba3c9c7b90f7a17dc3c94c6596d608f452b4c63847a133427a42818b3a17a213fc27f05ca0a02630c41b0249317e2bf8569188931762a5849a988315fc62e44a38afe310224ec49d0a7e128a62ec3110ad6164a62dc2d705ca087a62cc8c711ae17dc46c4c578aea126262ac61306be17aa629c30f044131460258c308287050c627c0810092024a35fc10d02e20bc21c9c30b034604321c1c39307060bc2261c6970986188631086be812b020412b804b012931366138c4b98521b1636286938db61a4a0a6c049029a024a335c30d0b2909ae13582d30cd61b743404c478afe311a624c081009a0252623c3110b29092629e854d07ed088e1248094843b087416c8222988b0c442c94c4386261652620c3130b2530fe04180aa895307e423a84a8987b15a42c64c3b807608fc61cc08b186f0a6c61ac6350dc219ba619c533184d30c60408094985f1b7c3304c2d872e18cc34783a507c6023c615c12b088930a61cb848300720e9a30fc08b0c6e187c34983a6984f120c2794c259052209425d8826984718e4610c6d10d61307e1cb8489007e0e9a60ec037040601ba60dc6210ccd306626b83ca982f041406b4c158d2e304e35e865c9823135c28246638dc2198a607c263013d303604f8bef97de198a605c4210795235601d88d50115302626982610451301e2b38590980b00fc1008487038d300e18583948db31b9c36c4c018cb21b843144bff8a5213ca5fec4cd09e52fee33086df0c6507661b5859d03b12fe604f8bf7877208a25fac63317e71b7c31f410382060bc25f8c6df0c952fbe370864097db1b2435e863a91ab071c31b865b8db6196a0ecc58108b618342f540c78176031c01941d383a6076401948ad97da235425e88ac97db12bc25988ae97d707c42544be981da0ff25f3c2f306e5) (q (ReplayFast.packedGroup 6 0x192634186488d3b1b8434e46598dc2196235bc6e70dc90f4e37683d28d531af437a46a78db61aa234dc6df0d351a8636f86b687a71a9c1e943bf8d420efa34fc69f077d1a7634e83be8d471a8c1df469b8d360efa192c57f064907c62c181f083130f740c442818b020a0262ac58318d931162c08c54988702146304c3d8afe310a5f5c57f18792fa62bf8c448953160c2544123810a048a093c085024d04a60428128815f020c05745e78b02179a190c2bb064117be2c085ee8bd316042f44125810a04921f0c39d07c1025e040809681230204048458d8afe16322f6c5810bd912ae2c184aa894f160c25346d18b062faa256c583095906e615e81b8815b020c05640a9810602a2049c08101251b3e2c28be887f716141fd43fd8b0a0ff2200c58508010ec61cd83b08d77145c22886cf0da21aea63cc2f1020e0b2c06b4c7783d218a21d8c05307de125c1d84c758ba62362603c419180d31be2c4885c814f04145718217041e118405381ae8dd7020c3754c6b84da0bc2369c6bd0da5319e2e98516814f11840418381054a0bc403180a698770e44362461f807a0914244861e8d8b017c3624c39847a022a36cc38104e60ab2362c06105e119fe11e808e8c630e9c29cc6c509e50b4e341863083cf0b4c29c86d90cfd077e0f3801b03bd02ae041806504ee02aa61ac3d7084d305e0b982f0980f105c2ab478f807a187a326c6e10c99195e3c78656975b00b406e46ad98de1ab257ec083084205e457e4ba9840e01ca59ec6290c6b1b8431a4b3b83ae0872358c6b10da21a5257ec125004202a2375c1650dd52be62d381708e9f00d4103808b186a0a7a339c0350ce519863a7866095c70174564c04300fd177e2ef82790a412b0e31a86e10c5229ce07e806c946f155c39a839f079525fe16581dc8f3700543cd497d842a042403f47c1804607823cdc02303b91e5e002822c8f271204279478f8da218b23c5c03d0906187a3c4c39b07611e1e103875f81fa01ca3aec1550c5703f40c940758db618ac039c075000201ca3abc3e708611d561f38ca6829b02040a6475187361d421c9c0e90725066e31c870903351d4e5f6808e8ea301441d8474f8dbe1a3a3a6c1ed04f9192e32586df0ca11d2e02e8c3e8e931cd41e547398b0a329239ac4df09ba155a398c1e305960bc238cc5dd0a411c3e1cf85568e1b30bc360463d8d0618f2384c6d10cad1c16337829c8df7198436f866c87ff16141ff46a581021a9237cc0850dd702dc63046c981061a9602e80a88d1b00d404543b98772175a340c5850b021172339c0890c6618d436f86e10c9618a408a800900dd17ae01a806e8bb3080461d45d78a22022a2cdcbed011916461bb86b28ab70afc15e80328a232fb427a446f806a081c61c44698d7a19ca230c16b02da0bc21bbc6bd0d910bfe187810c831303c41fe41858b020d9463541718b0217aa072c029002e009c095859b02e20b241a280d7030a041c189868d0312039423086fe82e300a40bf808302e216442f884690ea61d742ec83770d0a1bb4375855b0eb21d7c2bd85970baa143428882fe88d316442cd846182fe0204041846915521a440ae8461166d11a6041846908de175c0988ac102ba2e8a2ebc081010628dc0ae8a6c8b2305c42cd802901ca1644340810f031206143c3878b0c021e220c4c79303121e5c2f9879a8b2304ac00b80270afe1644168856b01bd06262fd86010f8105c6014812b010205fc2cd85d70d2205c40c482d10d4a02040bf859b0bae11c434846a581ca32243454189810a005c0138083068a035c1b180ff031105c6040817f0b36175c348812b005202140b886a50a8614f4168832106891bde0d988d48d4b1a942c9c57f0b251bbe04e86c380da18fe31f86df0c4d1a96040817f0b36175c34886a508d20392352c0290d151a4652581311669175e22f83c7025611141f98029010a020c0c0846f01ca1a440c482e906d6175a348c0e500520bbc2c8868b98f21caa340c7530eba18043ad466780ae197604586350dc218a403645d78b22323a2cdc08502fe2b8c2cd846715f1166e0958085010228ec333859b15e6175c57582390366022c31d863d0d7a1a0c32e86990d020b0424381ca8d030e5c00b802701be0f8c1d245d7810a04ac0408a3b01062a7c1e785d715ee199c2cd8af3072e103c01482cd069608c412a808b15f618f426686830cd71a941df46678102021451d817f15c6005c013803b006a2bac4ed82cd182d166e2cd8085010228ec0958083153e0f3c2eb8af7081e00a4045863b0c7a1af434186670d4a19ac57d84cd077e004c37b822d04b60c5c16683448cd7166c1e485030102021451d808b0c761af432e817f15c6005c0138481092a2bac0d988d50396080c1608c1713b5175e042817f08da2b8a2cdc081010a28ec1e48231047a08e43408afa805300a40d581ad034e1bfc37d80850102005c013859b0e1e043c51d80d7059a0cbc57582390e09166e00b80270646035a2cac6370b1f01bc2aec6db0c550d362bf866a85ff09fc3a642258afe1652014c3c9010600a4112827f06b609ee13d81f90a3908960bf808315520f2429082fe805306141af8c750dfe05fc0428ae30102292c014801701061c3c08786fb066a0cc4382822504721c245918c8b03b90bfe38482691675007e00b801f0616) (ReplayFast.packedGroup 6 0x1b22712c1091c470b2406b4e21899a08b270fc03d011138762f685e705ae14f46444c458b3a115c62245a18066156c0f982f08b3f167c2d083ca9c37005401181e49c3309e470bc16d015908ae130822a9c2b00ec2428dea8f1f0e5c3c7457b8b2e15ea709cb410b6a2d12708c35306e9383e26b85069c1b16740b84e0b881e10ca20ac4150795382601d8245011517762ee85229c0f0dac2f742238096088a702c4d70a0536a66d48cb09c070f142824e0180c60e0a660c3f5198137fe2108dfd827232c26fdc0351bf304cc0444cdf99be189a3cbc131082210c2088c6630c6a133411e869d011a022c08887969bef0efc6facc21085d05a609a8169196134d628585050b3e34d20b7c16f01513686675840f1b4137ce26d84d907de0fa42ab465f8cbe1b2a37bc2390ded37c6101823911a937be0d981c69bdb038439a4deb89e62fb40454de988221a72636c16f18d9379e5f9866c9bcb30541d34631872e120c29986308ddb10840c3409b846e015c376825f1836191c04d4de38072330a6f0c4d70a41377e05a82f09bbb363415080e915c532ee332865b038d1a8e65d86a2801300245394c4d8a6631326d8c0fb01b9193e266866b0c9e19a46d84ddb982a071a6c4c2371b11376601c8dd787ce37563ab86b10749374e0fe82a89ba331ac6e7c17b0151373623a85569b9719343318db19b6204526e4c41f083a368a6e3c03f09120ea26e2c4110ead370e60d822e9b831d5c35586af17e21a4c08a80030749358607e8d609b7f133434e4dbd8d4a0d9c3a54dbb82fa1a926dcc263014136de2668237045136d612f8db3899a08a26d7cdaf074936c60078228981f0f446074daf8d6233aa6d6c2eb04f936ae0a88c989b530d8c093425184a230c26d3c6570325369621284231b47122c24885569b4330841df4d9f99d635746cec6490d69366e36986469b33054c64c4d6180ae35826cbc48917fd363602e8c6b0dce36326cac1511961364e31e808e9b2305cc0bb86e71b1f0bc46c6c10915c5362e07a840097ff13245ff4d89899a30ca6c3c4131b0b0f3434d4d7980ba35e46594c6b815231ac61f4d839a72023a6c0c27704f20bc26bfc3eb1a6d32ce02e8cb29afb10140c94d7b82f605f41784d79815230fc084810118d70d9c63543dd87ba0ffa6bbc13d016e049a6bac23d0c7a022a6b9c1d5006535c616b81829adf055420981149adb134c1144d6b80c601941784c1782ee305a6b4cd370795192e2088153022a192c0c94d6780ae2b0a65cccb90c81359601181e29ac72fbc0504d6182ae3574322c1930e1219126afc62717e6357237ac13d0de935761e7815701392fd604e8bf50111171e2e383f30889356e26b8c0b810a302a6acc3050219355e07e8cb49aab00f42418d539a7202226a8c23d0db52fe612f81b317f1353e02080929a9b08fc0454d4b879e05740504d4983a200ca2bcc0d70af203626a3c23f04021bda6a2c16f0d91350e0558d4188c21b2269fc03d047e34f62438d3b811634e664f83a69a6f136c69ac4d90aad34ce2c48c749a6304146594d2f8c421312696c2391993134c0d98cc89a5708d4269868d1a5318f43354d27980e155c26d83ca9a4b0e6c1e540e181720f8206dc0e10032036a691c23f03fe34863468b3d0bd5347e31a8d1d846a022a68dc2390115346600588d49a2f00d41018ce718ee17aa67ac26119e9345624584910756301c2228d1389f60f2a688c2390d19343e21185569a1b01bc3148d098c6a3422685c1651995342611a868c9a0f2cf43464d0584721a343198d0397e63182680c495195d33fe02e819d02da05ac67ec6e700fd170e2e185028dc318ec3198c1b17e61b8267dc03b0366023c5fdcbfb1811040e125810299f309446244cf78b62140a2d4c053092a1e221b2c3650b5217ba67ac52d08dd31861e88c6099e72fec1144cf18152018c1784cef87aa0ff2669c3d119a533b6103806f18ee0e92647ccb70d55040e022821305521b64157826f191e042c0814ceb881e10c2674c63d0111339e24383a699cb00e4671c6931985338660d822881e703bc079803299bf2fcc04e4cdd8b6a14d427c4cdb836608a227ac5b50a6a13d264ec25f193a190404f4c9d8cc6133412f8c9d0d39336634d86c099ab33541144cd78d8a01fa66ac6690cd50136026809299a7015c6074cd18bde1872667c3ab01b9333625e806e999704d46584cc984d208a2663c40f0cd5331601e8cc387ce0e92660c3ed0aad32fe1de8432997b04d437a4497891e125c2ab4c79809e31e265dc6d30a2932de5f88411196e045265cc40f0d3932de008869a996701146594cb580ae01b2659c21300fd32c605b812498770e0461d4ac9820a2b22657c05107e21e22656c275187d32ae01e83a4994b133434d4c9d802608a264cc0570139323e61d807e9917090c3464c7f81fe041c1784c6d84ea02b2630c05717cf09a404f478b80ae027a37ac0b701b11bb6266825f045509960ae826500120272375c02d01ad1b9e107821705e11b9602b863317e6027a370c09f001608a236fc25f013d1afe07486be8db70e5c3c5461f872e187a2eac2330f71088e0408222874b0e5c1d243a9872e0ea21d1c39707450e9e1cb83a68af715ec2ea42c585620b1235ec34f17cd1a0e09a86ea8cd31a0c334465f8d06197a327c6830c9d))) (q (q (ReplayFast.packedGroup 6 0xb40ee4f83859a39627c0c97d05e13dfe1208377099a3dfc5fec23717f93dfe60d8c131bde0a3c66d4f7b88223dea7bec4cd1bde197c27b406b982615740354f7b825e10c27bcc371032d365e13082371b2d3dde0c7866e9dbb02dc09d8e429b2f3d443868d969867108476e4c05847606cc2668c330cbe30127bac371053d35de20d8d769ee7020c02e80450ab53dc602e83b49edf09c4056835d055535ce0ed8d729edb0ae415e81e490a7214c42a8f6b896a215a7b4c03d02623d947b3cc23011d373e0318dce9ecb104409884329ec70b340a2838b06953d861e285069ebf01946354f5d84e202b264fc08f193e0e920b6c27102da02ba7adc411081e278a7acc10515c53d5e1278f369eab06cc6ed4f5396522d5c7a8c1b31ad93d3e0998cea975b0b345d681df01f6396a6c2c40f09a63612797c2111e5d374602e8dd09e9b104c0aa81169e970ae415d83489e930afc15d81269e8f03bc0748e4295c32ca40988ae09e8b08c47a1c3e719453d060bc80a89e7f00840544f3d842a01fa79dc32106c230fa6cac13b1b293ce605b813b009e0b3406f4f378b9a142a687c4251a1d3cd669c8ef89e670f14284440b8b12102a798c01d00620772797c2c703bd3cb629e854b093d33c62308cf09e57019461f4f2987420ed22c2c58501ea0bc2793c5c51c1937960a28c7f035d0ac615482ab0612087a0e4c2b5056237940e44c67879a319a792c56f093d3c8e1c282ae9e4304045714f1f8a56174c4304f1d8266354a6edc03f1bb51f0609a87c08c9704bc3254d6384d2358a654c131195138561228e1499f708d467d4f1b807229ca74cc12f1d3138960218e2499cf00fc6734f0b806e339a23fc47f1e153a2e0228e8a9e3315ac2c945398a720e9a0c4c58503113c5e2e68eb89e2b0b340ef486790ca210c30088669e270e2c1574f1181d2061a14ec37105393c3e11a8ca29e1b173477f444d881e1132785c5ab09c13c260218105197919ee33d851c9d8b01147624f0788ea1b42782c04f1d211be609e86f89e0710646d14f018a6613ca6cbc2411b2d3bfe20d814108893bf609b831b02ce048a77dc03d19cd38e63648e390e953be601e8d1c9a3f00f468f43758d0a0dd277bc3e719d53bd605e8032887710ec1e54ce599ca18da779c3e319453bc602b8d5c9ddf01545394eed82661d52775c069076937c60d984871be13ba612186da8e1f0e743874ea19d4218da773c039047a022c31b86931851357e02b8d5f14e53b966d681829dc701540a880a88dc718943714ee18ad61632035c06b0016071a3a4c39b07d210e43a44dd384ba374a76fc51f0a460dac26f845b02e105a621081689bb7376c1d34bf983fe08cc02b803717f13b7605b8128813b0f3c04e4bf980de189c5f986290cc62fe276dc25f17ee1b7a76cc3d507f53b5e2078d849dab132429284f29da701746564ed1890232ba767c23f011d3b3605b81228b3314641e5455f8abe166427485b88acb15941614ecb859a0792764c5630585185e30b830d190d3b1e11d8a529d8b084c0f04ec38ace1632760c3690bd93afe1a2836106413af62b484a29ac70f446b18cc89d130da47064ca988223a24654808c8adb15b475e43b7876e045275ec3070b250ede1db809c9d7717142834eb9849e141a3a0c12d02a61d0275bc5cd0a0d3ad6349869e8c17182c6434eb38ad6128a758cc47187a01fa757c13301193ab60d98c089a9b00ec6a645cb8b96155a755c12d0111399e02c8e669bcf334c1318de699330f3c64c4ea98dbe379e6f3829a9d4f052c6274ea58272313a025c04b04a630c2751c04b012508ae269822a9d4315743af4e9f878600ca3e0c0b71996108c621857907ee036236ac0150f8119a633486d49d3b11d42534e9b809230c274cc41102a6045a74bc04118613a563138be797e62f9a749c23514f53a4616681dc9d1f04ec57e4e8d828a0e3c1a54e8b841a06d40ee4e8982620452743c213055d3a16249848d0aad1aee0548c3f02a2097435d4c79809e0b340f1802d057a06d463c4e8389ae105457c83ca9d0307840ef81b7059f0b3c2ab425984b2025a73fc411025e045268bc0571a2d39f60ff806e9cf7090c0454e79874a1ac42174e77826639d62198ce999d21ad2739c1310ea939c63578e6f8d260e8a736cca9011139ae2e2850a9cd304cc71ece3d0119399e02d867c9ccb00b400d80dc975b013c5d681e49cc704b470f47e985ce0b5c08647e78fe21f9c20187e89acb00546b2465d80ae00d432e4e61809e037472fc02d03c539766b2807e9a83150c29d8d4080eb01d431b4c9982ba326272dc1fd00e539660a780da9caf10fc2b885ce9cab116c729c36b0bd9033e0678ab509062aea067c487090a2b3a05fc0cf017e00ca728c4971c9f014c3c44cdf80ae337c03740e781d6039c0194c15807a022a361c0570d86027a132cbf117e60f3c13241cd982a0732726c0571379354e01e8d529c970f142814ca3807a328a724c3c51c8f160c2c0851c9c8b015c0374e43809e035a720c0b501ad33b601c8cec9bbf013c06d80d90572377a71fc1790d91338e67186369c7b308c2184e3b87ce10ba71cc36704f938de09580d69c6b00f46fc4e338e12064a718cc21086d094602082509c5f174c2284e2d861e087a288c511011d38ae1c582aa9c5305940544e2782ca) (ReplayFast.packedGroup 6 0x26c61d089b1046233848058ce1136208c43a582710d92354401e9023203e40a40a78d8d1e42373c0b98f97054a40841f1812d074a10fc347834717e20c5c7a68239171533864d8823107421d2c138825d0d9200f422f8fa31966084c074818320123c5c7828d770d2e131c0d883171b8530ae2ba8c2a9363338480b845f074211ac7798c3d0d9203a40a78ce1093a010c3a5827104da354402e80831f52060c20d8f491b1a151c4b889b10372121c2c487a500653bce0a7874b008609c4364845f1f523bcc06c4ce187421d2c12e803d1f46084c1258f1720123c142638697036233827e4cfc90c6d3fe60b28ff89b1f3c846c74661a03e2cb43309000a04708e44b75001965a3d445ae4fcd807a07a481f83a6985730ac6a94fa3849e053c81746618cc2339a7cdc24f20213d8e07481829b2704dc09245cb9b26339a2dfc5bf0b953d1e11e902298d315146344ec58a7e138269ec145059a0d02650c3eb017203625d6c2cd175927664ec8133025a27825d6c04f1f45045e2ba83f70aa2127a089c113022e003c1de822c8193032465090171a7a32841238bad1942091c7b14d3d9942032480b8d510192328412389d3007a022c651863707c615743498fcd074d3286064803d1a7a411a3f6c33b01b90846108820b05e10326822804f046232841098f471aa6120476286d503be06dc0da807f095603243ef84b30fd93d1e11883a102564102650c231208641148248bad9aa200f41cb8f472002354c0448ca1090218dc1f1855d175a3e6a800c2cd009e354401e812b2096400431481e91f470e9c1d2848107c63e8a825c9f1026628927a3c2cd1aa200f41d0814f20123ffc34c81fd042218f41698e45011227c409689e50df23d1c76e5049846241147b1c14507163d8c16683410b4611b4027904b005a07942b79048a097037c2b8904988e2173a7e2cb8517163f1466250479aa22df2822cd512045410e6a88ad6a083084c7ff503f8902142a0fbc5a103ee0bc281ec2d905ae0a1281dc24f0a16172469a503986720aba81bc24f1cd540d61e284449fc7134c7f150339ace0222818c3cf0ddd40be2e68f571e2e3d8426c85c7093d40b60968b12a05702dc09a80d6a05308e44b84ae796aa04c457350278652037a812c2391709408e11c8b7ca04308e4577501f84722cb280ec69905a629ca800c03d200207f4722501b8b9a142280cc54907ed27664ec89ee92db25b406f500d86be1482137c26f2019405e1098fd89ba3374416d82d71b193f66123803d07423ffc7f3812b1fb1405609d8cb0a027054409d840d19613f8e01e8fe2a0230e34157500b808a084c8078fe71e0a35e423c900aa01f0ae415e81dca01b09cc1784f479e8e0432805c53b093140261d383a509020f8c0278247059a053c7d1500788be286a802c2031bdd400e6438c890ad61112398c04f1f3e008c03187309f970ae47e55001807a3f9c1668f05090200b41d38e430d3203ec1698cb4975b091c5d64fff809e0b347f38f05005a06dc62b80de9ffb06cc71042a7871a0a9a7fdc0fb1db93fe609b81ae8a7300f426484830a4a14e27e3ced71f8d3fde6c28fc69b2719847a8496d9b260e9a4b5c96b12da33c26fbc3e71bed3fd61e7869a886b18f434643bf877e308421a4c278a62309a7f9c4c90a4e13c27f8c4c90a4a13c2377c0570ddd3fbe2c085229fd70b347f5401b805a006c06f4fed85720aec1a04feb9f5e3c127f4c37718c53f7e1c58fde9a77120469d4ce399c6023a6c9c6990256364a7f3c2471e293f961238f6288571a5c347869906ee1a6c31e84f70856023a7f1c3d11fc309a4370c6e101153f0e045863b0c66306c5f98fc3013d3f7e12382ae9fbb04cc6d84fdb825a05547bc4db18b6a10ca6b7cd6f02aa36c276ec2cd1db93f6604784811a7131e60a28c7887ab03e41fd83d5028a3e5a03ac1ff00ea353279ec12d0325350e02e8f3d1a853f5e2648525184d3ea605a8fa88a2316d42884e6d825a39b46b74fd5873e06dc019429d8a6a0a727e9c4bf112d3f460fc84ac9f9f106c0944d6f825a35ba61bcc371cf53f362408bac9f970c041784ddb890e376a7e4c69319cd3f1e3478de29f8b1ac477b4fc3801636ca351c0b907ed164626486a289f3164427c4fc18152008406b8301035d3efe16580da9f7b09747c54fbb85960c527dcc26109a606cc66a4f55890e08cc7aa46cd8d3a1b32140c60f05013cf6022810b1e793ede491892108c13ed61ad827c9f67132476b4fb187aa1b3c06b4faf805a390a7d6c35f0bd93eae03181829c6338c434a4fa9816e060a7d3c1e91bc53e960f1802d01bd3e8e06f802d03c93e6e1f38a249b63064c0588db09eff3dfc34b4d898a6636227c7c1091f1d37166108dc49cff000c5f88e7e9b5b14cc7cd42e785ce36b27d0c6631b653e7e15c82bd03c53e760018e7e9f3709746c44f9985720af42a185530932078a7cbc043020202d406c4f95842a08341784db787e6155a4bec13b024d05ee0bd897d1b6d3e4e2408bfc9f2303a41784f8f8596390a7c6c363068903e608080b501f13e2e60f869718363e26266823b19b5362624184cd046e362400285389f0f305c37c4dc187ce10440978dc09b6f3c840c14d899b121c346db4f8186c209f20bdc04500ba05ec7c0497d808a01744be8c1692ff011410a897e9f0b)) (q (ReplayFast.packedGroup 6 0x378c01c805720393d2624087509e6b18d46c64f258b8a383a791c2431d5e18ec31c8377184213d41de8fdc853b08dc12f84f51eee0a72790c035011d3c0e0fa847d095532fe046863b0c720ddc6108cbf09ed3bce0a780b7204e35da769c2331f713b2e05b8f8f010a39b47138249008a1b1476e80d102020bc47ca81b503c600cc2ba870e9cdb14ec80c4e278aaa150c1fb4df7809e3b2a6eec0e901d602a26edc5f3108137467d086409b8b08f47f14da7987e0d9c0544d9188a60f2a6c7c49500a60782406c1310111027602b809c9013205c40682911011363611a8eae822318d461c8007022135e615d82bf02ca04d40914d758a86155415c82bf07ee037a6a2c0051811350601e84811e6934a61008f549a2b08d47f1441589ae105267fce670d0932ee15d82b9049e32ea677cc0904c21bee37d829a99c709541a142bd80a6095415e4b0185aa0b8c15c82bf1601338615d82bf1f9d30ce0a78c328ddb0b7c17182bb057e048c3768f48997717141a149418496250215ec2bd057212540f2494184262502659c051006530ce2e68f4a8d7b371431c467784ea135c28f42f385e619dc35e4ae982822ba25c5c2d505c60432580c10d01ad2ba620d8f4895c3036418280de936304b458349af9b4e01ca328c651032525f605b831f12f926b66ba86ca802304b42098e6d079a02240088d2892e333bc222496f829e11124b6c12d160125ae1cd814f1a2a32ba375c6eb1e09085e024821692d3157478d41a5834a18da4b2c4171e0524fe1b682ae925705e4619491f816e25f20b5c411025e36c209fc5b51fe5025e126813f012d011e1d9816b008d242669b901a808f0ecc0238213008a35e4807824b1f31011e1d9804702d705ac4c14047808e05ac76986b987662ed21eac1390099029e32f84f2808f05ac02e8083014e26041cd80470ab5029e4848dd102d6029c1d98bb0814f05ac053816d876629d2053c3b302da0f34053816b167e2dbc57f803b025a0554209874b04ba09b41388d8f09a608e40d98cdb1b9607f43328c1b0d72196c31d8451038e19fc2e98481176640dc5db416d8e961b241368d90814f3744021805d02da3d6405386e719fe0f52487c47709c214f424d4907880e1f4a3bac23b047a2962330c77503821dda076c0ed0801083e12e8f5082f7093c791416b841e084c021816b02f60e841118f991236243a107ced30cc2083c5bf4217849a30c2107c66102d601747698907041e085c4d74907920e26b2107c20f0086243c0fe891e925308ec6f7491f8366376c1188c308cc31984483896312ca2424107490f80ba2b8c790810918d524263a586c91d2e09c46ee49079f7a1d2a330c20f02d61d2c74b826d04e20a84330897112de363a330c23104ba172a10bcfbd187d083e107874b04ba05ec7c58a5a841f05ac0bd8a8482d705ec02e82510cc205b40b58d311eb224444878217041e33c20b5c05d0cc205b46a2825102f60e841cb808303761d2c3648e2704da05ac23681a100863d6449482170542134c6a08fb7120e25ac16083cd0826156c2d880a71bee247a483c909120e0bc2330c25102f60e843a58271136224ac10986611f4624fa495c74b136209c4495823104a205ec790896912d926c6021874b04e20174495823104a205ec1d0808303763e8c4b5893f0ab625b648d8d8c92d70e7c1e185071e4a14124b4c90f12830114807492b84a205ec1d0874b04ba09c449581fd04263e8c49f89290cc206cc7a8803f090e32ea49fced31b9e2e2a495c74b04ba09440bd8f21125224ac2e5866092570944021824b201e246c6bc49298e9609c4769892b12523632330c74b04e224444878d8c839b151c0dc41a58d260ea20bdc6c902f605ac7138d450e9609c4136803d08da06940d38cb3039a08c415782170cc225ac49f8969081e0f9c0988dd48cc308e40e642c18a0e142c26c849e839b1b240bd81a5196606840d3846d02d6389c3a5827104da00f47ac81fd042e0a84634832106820d1c16085b1039a24fc7b48968839b339c24381cc82f70e840bd8661128208c480549418cc2084c0bd8fd88cc305ec3a582711aa225046e78661204640a46c646619aa226c40bd8ed30e96097433089411c7e06546e78271007a2b824a0ced31aa21d2c12e817b0cc226c44a09025026608e47e249418d921d2c1388fa91da6354412e817b0cc226c401e894102e625b4570c08f1f9225bc4b88d8c92db017409581331c4a269c4d48c6a928300f40ca808f1f923f120cac133205905ee02189b10d9205443a5827104da00f41d0896d046225046598213201e03ec0bd82af0a7615241b683f7059a3f9c7828481005a0e9c06f869502561c240ca8950928326c401e8ae91c7e373c671896915c2338449fc74b04e2250449f8d8c99c708e44b64ce19986104434a8c210ead2ba64d883a10e9609c47698b8a92db010c4d8874b04e209b4364803d07422ba4109824b201e05ec29d854907ee0b347f38f05090200b44b64ae993620e843a58271007a3b4c5c58e3f1b9e2ba44b48ce315c304cc5704ae99da60e843a5827113622e2c71f825d007a338466186970d32306c31e8f51011e04cc0988ae899c300f46708ce70d2e306c7a88f531b8704b458a49698e9609c44b389691b1933867e4808e971711cc1c68f9b206e171462f8f2d19a1) (ReplayFast.packedGroup 6 0x24641cd89951152156c483c055129d213642d89071099253e4c888ed129e00d47aa499588ce11c44cd89a10a56153c16f81710a860b542c989a11a662652573c97508be23b42a982e10956153c16f846b15ce05c44cd82750a452b9e2a182d50b260b8c236846b021a253c4d080fd0b1214ac4414919842e2462454c3b305c20b5402983af043e22a24d8c4b50e5125c615c82bf17160372454c5530a860b8416a859310c712ac452484780723184320864303d2157442383a68dcb1b94346485984fa02b2423c4b31c8920de0a58d4e9067096c40f47f184c60f44754476184b60d0a367c5891031051e0a3804c8caf124432b447d90b22172216c237047a299a1f0c3b3093d056601e815907510c16210891e805300a42bb832f06660c1416688ad07c20ecc24e43e18a0e0ecc23b849e85830b0424e43c98be620721bfd0351d6d0a762f9882c8517413c11a823916cd0a265a489b1150106563f88a7681a30d7c0b8402981a200a2087c4cd0539033611b876080f3065457340298ada00a203bc583114900a618288ad00520cbc03e8078805300a441b832f060a22b403e8e97059a1d841549047114900a60d68287005201dc41b832f06620c8c1998305021a0e5406680bd059a01f41ae835b0122048c03c810f05160a241bf904d0fc50dfe21688490976211a144c81b051220ca145cc59051501e641388290982201a014c305071e043403e807900510a2e546824114b900a61bf838d0c26229416880bd019a0cbc19183330572160c8238fcb03ea0f1c1e485af0e1e22a4145802887930f2474f43c7878e0f04019437b9d8e2922087c8631032215c08784ef037e2bba03bc0bd06620ccc03b845f0d9e0f6c4b840779a9201dc2bf858300fa229203bc0d106620ccc03b835f0c26117c57c844480ef0b44199833101a235646a49035065e0c8c18282b907c20e7c03b80cd20920dec03c847c9d0308d43b0447d873e00cc23e88a486f707bc7e5837b043501de2a5839f0aa2011474080771ab30f1c2224d49835a35621f0cc0707c101de02280771a9125b61768f5e906f0cbc199850a8fe325b45a0410f8fe220dc0878800a09f29ac1198a5ca09b0a243ef4747836e155a3a2c35d03051d0e3a1874708061d120f0c1b503c1412e1e88fc589923f12824c61b19110f861f085af0aad216625c8858a08f0d6c2c181f91f95233e25b885a915b06b408648a983ea411a452c8a5115a234445488cea08f07ec77a502980ca02a2136c06504da02ba77ac0cd1de907be0f790289f4704147d1465182a609943284d67806a359a822c52b0b12236228cc3c508ba14641b484650bd1410e26f83ca9f433e8435a44e789ce382a820c5b51ec940fe2da8e0aa0630fd47284d3982ae40c233bc0391a721a320ecc4d7015609d433b8c55015a14840ec8502a05f16345f585670a05066e6fd8133033540b60ab8db8a05307ac01950278b4a179a2afc4890abd3f5e1cb8d848ea700f43a98fd69833020c60c44018152018c2004185830a0dac0c0818715f203bc0934fab98b63eaa62ec39b076911e629e8c5c837311e40dc50058aa2152c213470d806e401227bc4cd036613dc386822c9ce30f9c7388436919b186c23948ab8aa214fc1fb48a1896e12bc45048a9896e22a2452c8a5119a229c25888aa919b12fc25c88cc914b130425a84bb114903de0c4803301ee1002811c0690219408623a81f09ad3103c1e780571939195e1cd8dc91ad1192e0a58092800704bc32581530006064c32b8d56a03f0fb41fa8d34a03b3724701501b9b9213f46924cc989ae349264ac5210a3a07e42554c65825e1d723c0c12d0f011ee63f48f628f0309943198e628ef305540968c731cc51dce11d8cc88abf09140d243d987b20f5c093451b8c060dcc64a855e8953146c254476585720c0c17847618f723192145c7610ee61d94145876c8ee70a5414487808ec31de43b0828f0ee53ab616c82eb021936a607e89ae919317444644cbb84663ab21eec0b71b5103e61c68cba80bf017c07c40f181e20f7235dc3cd0d753a067cf8e80993b08dc64e4ccd8aba1a4c66683a6a03316941e54e559caa3b040564e7f843a201a3abc15307ce10443ab8dd51cfe1aaa80bc0b71b523b2a6b3cd671bf5402e05e81dc9abb0f3c5f9869b001a3572804c0ab1c3233c2800c3710a6e20f244ac58911293b6e00080051db539f601b8e7c9c0332b40558e0099b3132466c8bfe9fe714cc5fe4cef8a5a33ba7f0c51d0cf62be27d3ccd31f4e19022ecc52d04c617627bac5371ee93f7631d8fd9983634b2600c071180240127e7cbeb1dc21d427e4c63f175136e61e88db88ccf00d411e86669f8b08f47f04fc385720c0c2304fbd8532201a5e1c105028a06ba5cbcb97178614dc5ca4b978a6614c45cb4ddb87ce3c3a62cc23f04862e1246ecda704f9236e46d88dd18b1219e464886691bb236c46e48c99192316446d8dda919317e42fe85f51191237630188dc91b718142fd860111b50ff6171855507f9069601e81a5011d3ee62428a589f6f120c2438a609f47010c3e04259829609624b4c9690c85367e7a781331b3e1ad40008fa18c7a37e24bec42512f93dde1f88ef39de63bfa7b4c24304be3f0a7accbef045d3d565398b3d1bf53d4e2ab83ed07c13d367a08179125601947c080ac9e97)))) (q (q (ReplayFast.packedGroup 6 0x16ba0e0c1c30be21dc43c287b70f220bd42b1859706aa0dcc34486870cf21adc16285b90382138c25087a289331c0c39482990e2900c60f28031003a078c2b4802518ba128c03f42fd8e5213b438342cf8656024c12d42918afe160430e41e587360ed41ce8733038611941fd829103da0bf4758807d03ca086c18882cf0e5e12d43ce84070e750b3e3d9873f0f3d079603e829103da0bf439981c31d620f0c1cf839b003a00bc2588e470a3a176c30884990a0e079462b899a83cb0e7c018801d073a07947b682ce896338e413f449983ae12643d587b309621e8a24cc7ad095e12d43d242fd873e12aa148c3c30522148417e87290e4612bc38f8499096a1cba148c7330386184c14842fd873e1b42148c73303861c543be86110e161ca4148835107860e7c39782fd03e307c428f42fd85fa0d94388851b0e3e3c1c25a87228efb11940e1477785b60bac11044eb8aee127a24cc3c3073e0e6c3ca856903ae141c24c41bf837e1dfc3bb877c837f06fc27684eb0f4d3ac61cd83b5073e3ac40f887230e52084c25a84af0e5e1e5438f4eb18e063ac475dc72f09821ca2758c703073600740128729076a01fc2518569097a1c7a3cac39f07361e521dbc12d076d29860238a609adf0e747c54c2d849e3aea4a0c57f00ed22b618588ac8ec70db43b1435f807a0e9a140c35f0501070e2d881c291b704b46b747af820e3f023b3c03d18591cc603287308ec7232446d4757825e1d5a0e4c03f0391040e4a081028bff1ccc0e1c1c312de17fc394473f880e1cfa0e1ceb1209a1eca0dec1bd0ed21d9c0e187628f531edc3d784af0f513ac61a686009d27057457246018e2a3a4c4b7836d0c013a4e7588c5c972b0e7c1cd8f8e89430e7c1cd8569094110b62168e9317291ed61e1878386b640323bbc4e90eed19863ba8bb2837f1e8c27787b4837b19840de81bf0f0541767708c3d01b926062b889808f5b1eb425d87a08f7712bc25987708e1f16042ce870e8f3308d453a47958ad2127a300c7950f6a1ecc30087908f2b1eec3cc85ff0f291eee30286030f7541364b7872f0bfe1cca7b3cf67086526860ab8bf492df3a9c1cd8a89176e25bc6a88bd692df268c4d0904d12de0f0c2834f45861241724b7c96f1d4e2a224b7c9a3134208c483883c1073e0e7465183e31e8a2f342df896e9e8b3d1483846c3806a1b0a83ac01d18620cd40495073840e3372838c39b176d3ac600e80251d6141be2b78498876f003c0058bf117e60eda821c083083e410a7bec23b1ef9056e16d815aa0db092c28346a381b61a8c06b46eb809e0b3412a81450dd50ede0a983b699db015c676506b846a33d273cc40f1cf141a683284a6a0cf104473a506583f2315428e5063883e3a127decfbd104d17962f28520a0c315b462080dc986f0f3c2078c9c8fe314a412187f104c6000461b505f86da0a644044f8f8ad212624bfc97f005a3e3a737ce6f0d3d15d61d58575087219f61eb83f686bb0d741ad80ac81c7038c1a9867ca0bb0d6c15283949ad7180c14c8372815f35ac0574f6981fe00a20fcc51d03f21482740c4950a0928de78184ab073e00ca1f5c3eb07e628da5f7c24304be3da42668005000208a45f786de94c31d2c0f68e388bab033474085d514c1416e1f38e789d1b171416682551d193ade12a850a9a5f34bc1d4437f8b9a0dfa484c2551211125e6578f91092d171e20c859f08890dfe75b85c706fd4166166801b209d1d1e2de85c90b5212541f68747209d415e166825506953ff660d8ffca0ab2fac77087889e671264452496592ca3cca829c4170832368c2814fcd84623f32828c2db05ae061a3f6c7ed01b13dde0288f7689e7133411d84f2a09f09546fb504d8b7a17243875049881e411e2da842ea07f07fc01b8cdca06b0b9416b8220a03f08e46b14d3b807a173475b8503046234ea7fbc4cd046e18c27e5c4d7205d3e962078ff49f27108409244f98b6a13e481f4e9f89923a7a666c24317fe1b043658bf30c7a303c0008e7a908f318432386d30c8600d402b84d304d20f444238ccd0a293d5609e841b0df20f740c34241848207fc7aa4b2d846208d4529823318a22cb27c8c0b9009e053c16683eb01bd3e2e20e83ca8b8f0f142e38d7e9bcf14b41038de69ebf369c0c14df584be362265dc5331f251bee37d8cba99bb015c722863f181d1b1e2078cdd0b6a37d43634f558a52379a763c38d0c393aa626b8f168e93091434643ef87de1d22697cd2f0d2d3a7e2928e149c77060c1b585231bab148423dc47b0955356624a901f0b5135262408f569a07378c681868e9a8b0e5c7fb4d07846a351468e4c7d807a04c42088dd4861f0c3c35f47e5987e018c1548f6f04211f7e3ef87ef05321f92636c2cd009e3e9262cc3671f212b9e8138c7d0a0d266e16680dc932b0ef471d49918b6239d24c0c43f07ed258e39083e10769214e26483d10cd5172e13482390b95164e1348f8a87c325d448c89750e42260402385530a860b8416a80c90b2612ac4a083e112c6121c429472187661c82483c2391e411c864838720915304b40a987dc8e430b8417180670aa612ac2a182d50b260e6c454855b0e4a1c8425a872a929f015c11c8d071839241e4ba85530a9e0b8416f8ae7129e09d44838c6d0956148c2388170920f09d448c8907187d253e573808312ea) (q (ReplayFast.packedGroup 6 0x179c2d3838e8cd3093c1bf41e58a5e0f340f245178ba614ac26982691a5a19a428b428f9012215c82f828e90af20f414688308f5b0f1420c84171d0a140a2f2c145020a3faa13cc2790bc917de57485f6824f021c0934651825a19421bfcc3306fd0d565f587ac857b0af41aa480d85c2203221ac4351a8507d604281f490ab013c4cd481388ea41a21bfc14f06fd033627180cc89ef08ec27b40e385f6038a406c2eb12d91f063838ba0851f0a3c41747bb85ba0bb411047b78b0e390a14ec829053a20aa3dac20714d10b1e16383428f671ecc5668b4302a62c0a3d9c72315560554550441d883a418a3d6c6d7188e077a092c1650249147e41e851f10bd006600c8f848df7221c44982991121181637d87ad0c0a17f443247ad90ba17ec43043c990360f2440c436b86d607023d5c03d193d1bee41e883f0bf2210a25ec6fb037b06f426084bd10ad0d9e1b583670a411bf637e87ab09823f4a3d5c89b097a226230cc0b7009e405c06f46138c32184c8328e4a8c7f097c02b83cf1c8a18fc04f47a99f9a1a323d3c36b1c191e966f18c771cf91e8e0058e7c8f4318dc2ae8e448f3f3394346479d9a3234823cac16913bd1e467508df88f1b0e7c2814673826210443394785836608cc113402b80ae00aa3bfc05718391df67af80a88ee31044734444d8c72308438486330d4204cc0ab83cf089a3d3a3b5c0430d9911366be844c8ed3093c1c282aa81ff013c166814501fe39023a3c27307020aaa39fcf2d0da21cee0b890648063121c018473783de086a399c41b094d1cc602281051e1204d43e081671d951cbe02887168e530f8c786472382ae3a4a38fc16503e11c6e4068df915c91c5e66087888e2b2cf479047119e5a40142138541093d1c3e2f085db08e51c2e05c80b7084d1c1e380872505321c4a366c085016e00ca12bc2570d991c0e0428da5071d11f623e84c1119d06de0db804f01061cc47ea81e30962030406285948dfb222c44484bb11191bee40b88130976206236ec2d505c2088480746d185ca315433d46cd892a304235bc4d704aa3a0235ac085016e0a1c3908053048e0b3433c8fd5091e386a352c13113bd1a4611a8a08815f07dc05745bf8b7e155c178831d06911a261238ffe8d0f0b340a28e428cf325f46608f3886ab16a41fa83ed1a6e12541aa460f91ba30fa305c145209e0b340828fae8c03041476e45ff8b9a3ada1f9c3f31afd17de7c88f3912fa36da1acc3f1180e37b469242b587e213b424b429f8b9a053c12a82cd06920d2c1ac8320845b0ad41164205840a0dbc14f45c784aa39aa2c5cccb14810fa61f485a88b0f006472f458189b616020f3c58b0b0e079a2d7c407118511164b284448b43093c715459f847a3aba2cec4c7071d05be103816e8b3327d42428a1285670acc57d45959f7e377a191c4830645160620f838e8af7095478a455b883e137c1c745598d4a1d2c6de8ee48a3f17dc43042b3816e3e4c5d5422d856608b228dc2472021143e12785bd1c1d142e1cf8426803b00748214509803a344a276c01d0b8d10ee00e843a81e7007407941f7803a07da0f7c01d03dd039e00e80e68963007477a44a7803a306207bc01d01ed128e00e8d5a894300746c84415803a105224cc01d1ae510d600e8f728797007469343c3803a166205fc01d017d0f0600e8e82877700742ad439f803a167a1cec01d0b410e6e00e8c0a83a700740e9438f803a0f2a063c01d018d00ce00e803286f304c4572435584aa1d1c28443318c6a198c68342818502335a191c3e707450bf618b8304814f004c1dd80a7038d0be62c18fee85eb08c438642cf846e2cb2162c4950a150a9601a803914990a5621a86b48503040401441fb84c207fc11986fa83eb007405b8cb283e304d476641e589a609843668c6682bb05741e7813117e9070e00e81f503f600ca0e0c01d15f240640b841bd90aa12fc42e416f840227f2093c127025a1b72093c69115c900be01a85951e4100ae09989a0804b4094546401d803a25bc012802b0e2a1ca401786050e5e159c38782d50c1500be00e896f004a1c5439485fd0e6d007601789b1003900be01586150e5d0076015860d003a1c8a012c02b07360e744c080250e2d00761cf801d094d0096394802b005e311438d859d0b0200941cf839d024e155c2b384030e5d049e0158963052a0cdc383402f805e25bc01587370e5217e430b872e805f1864015402580561c0c01282810e6e1ca430c802b12de17e4640872e804b1c0c00e87b5005e0c2401583c3073e00943078e0d072a05bc64681f0805f0f0c1cf82a503e100ae01786010056049c2b6861c824f00bc30081e50c2206f2017c3c300560cbc2838323005e0f04198812720ea070475881c30e660bf437e8b3914de04b457d41c3871e17fa0e0c1e50e0600ac0f284990e520a541978706837f06b460141bd9d761c0a015c729037a00ac39741bd83ca13043814031807a360a015c1e51d620f0c01585071e622e540df81bd16d6126430d85fe80571ccc1e180310f2a140c2bf81e5073e0e740e186110c3612644b181c1058a155c2ac801d094e1ea401587690f761daa015c02b11421e32015c597038617c417c83551ad61a1434383790d6e15ec2dc850f09d21e8200ec3c3003a00ac012802f03f228dc28e42c59d620f0c1e0801d059e) (ReplayFast.packedGroup 6 0xe5c1e882010a5a121c0e483a91cde130c697868f099e13442be84a50a261a840af8450998b29a45c88e7716ca36646624e779722229e2e58b66914708742c98db71cee0f9c100852d090e228c08b88a69b6f29641f38db69cef40fc4dd4db794b233b44db4d0596de2bb47398b7897030e945c08331074a2e041d98b651a0a280a5c0ca5b076636dc4de40a7800e029a457c2630dcb08d43724763876626f228bc03520e50e9671588af1702119c3b185170b960e9228bc3a50a2e2ec2430cae71e3d145e1e884710a2e2eda1d2c861007a0f9c1d2868f1fae2dea430c50d16e611c44308b769c3b09a437247639c3a39dc286848706be1a5c31086a9178e11c45e6852b0b12174c26286070c1207f42d8836d055a3b0481e82250ec539de2388e769c3b14345c184711712218629585890ba6217470e886091a716d446884851d86234a73bc3d11772145c5df4e5b970a35445b84b81915e0ecc2338e5b08e23f3c73b8d911a0a2e0273bc50d1442286c2c4852b0ba623641278ae69cd712441fa87509cb711c47e78d911cb62e0272fc7250bce39761c586049cb73a7c5eb4c5b90ba3b0c42f48af94b622bc233859307a22a0c2078a75072e0f9c24384d31cdd22be1d9846714b614344de820308e23f3c5418a890a5616242e988af18b62362720c4c9072e3f1a3b9c3d10ee5371e75a8dc69c7300d48254c33940630cc50e4e2b88da10a46bf8e2b1a0a2c9a715c4291afe2c9c2e58ded167d385e0648b3e9bdb0ecc4f64ddf8dae3b8406d4dd18ba61f6a6cccfd90d2d2bce0a68592910b085c1e8888515e535ae1e884d304d206cc7ac80a092d3015c4b44d5f9b1229da606c3d1110b015c6cc45938b262a023b9c269181a1dca2c9cd7f0b26221451c4c678d52319c23589c698cf14b46b5488588be319c4428d5e9b7b27042868ae706aa36ee6b989c69abf26f46af80391a0229d2633cc67147125a64b48cd298cf2214726845f08d6319c295852515353696073810c910b221451c4d9b82ae3692442c88508be29a4541852d205a191c354846b151235ae1b885890ba61822442c50d04262214125845f055e11ac1a68fad150635cc544488587662212633c3d1150a2a0c54484c904d2055c6338d9b014522161098d6a8b2735fc2c988849b6f40fc5344da582a629026ccce951e35357e07e8d5e9b17362c52d48859b3228e239ec73d0bce22126ccc45f14b626f407e8d8b806e357e69c8a828b27357c51c83b3123619a453a8a5b0b262a124f5ccd301fa3f22120c9eb168a09045924d7f9afe362c5a4485b9d66216a6c8c52b18dd362e0a18a811aff11b46bf4d83846227b46f38b329aff05345274be797ce1a3a6b9c52b1a6534be10084871a5d195615786550555130e243820109860ea2344c13b0d11297660f83a307ce2972358c6b10645186609d86189ad7053c34442b5829e0ad232fc1531e7913ce32f84f29abf296c6a18a688f47350c5bc45e5848e17923cac1310f29071e3d181c697fb2ff46aec3e31e91356e210838e9a8708040d9823319dd34b614385d504b6081c73f4d27850e081c10e88168f3b07fc11f879c8f5f02a400a87ae9a4304b44ef4c81990207c268dc9c11aa228aa68cc9bf1aa22892689c2e70ef9343e1388e1695df121c5774d078aba396a679c20b03c13396095812f15fa28fa66ec239036633cc60a464d89a61932665cdd1013d19160a986451b311116330868c8293093c2e681490889316e62d85ec996700dc6af409d8e460272658c3e30b5119361348c668b5b18d43268f9d1bf1139e2738c8c8b5716ac2d64ca581fa294a08ac49102291afe06c8ae11d5a1afa32acc5b1905051e0a38a5a822b34dc38140098ca61954326855d0012045264fc01b1bed32362078d5c99030c6c63f4c7780763f7468d4c6d9d3e2dba62ec40f194916b62d6838e988b0b3412a8f390276186476588ab1a1e0c6c2e483488c330b3430c4ae380ba020c6dd874b189e09f43a68ae303e6031a429c41110a5161e0a285868cff3294319867e8f6f01147ca807e885710ac6e34587820a1eda05ec0bd0b0d30ce1218515011530662bc867d01b1145628a863a94df30f436b8c4717d63972468c589090a23423dbc2cd0f6d26864be85ce8dc300fc537444b87ce1eaa1fcc411081e2c220f3c7d5109e101c202885d188221220b0c03b1d9d057e225816102be0fe40f3433184c60f44269823506621b8432089a0981f32ac7eb868e981700e46af4c03994a1a3a28ac6d30a292fd60c087b30ffd2e5669f8b7c96d7053c6364af98836050437c83dd1e223b72537c4891efe371a51bccb107ba3e5c0c349b185c60b8403383ba9343000460747318e622c2a4cdc3e71b3d1dbe1e6876f1da5260666e8641000e1a724b7c3e30fd900ae1e7802a92db0ce4091402b806a00aa4b2c485139123762428ed48803362c20044a989521872467c235114106260c48fb101bd22c607e865c83df07bc10c48a1881e39a244cc3cf17dd14a62428b728a2b14a4264826307a233343f884b30a2907ee29481fa912715b462081e2912303f43868c130c5e01ca446c1050d0d0b1612582c487d30a1c390824b07620fa2445c20311610fa624a83e91a69221e32c8ed10e1921961b8870584c208d4198870490af3f6c6388e62901300f473b45e7a04e))) (q (q (ReplayFast.packedGroup 6 0x25446ac41e5813e0794111c06d1c722d320f2c06d1bd9027e10b809f03ca02642c982231e9629d2142c423084a3a14701409f898633e404f4223842e088c6bf81e500ae01b41e884a51499088e04f8cf90415027e10b809e827f378c3478bf30d3610342088ae51b5637f204fc1e500da0f4404c8593050a027c6528a53124e3d2c1118a7b0d6a290a04fc1e50132164c09f8f4b09860f4407e8223147a0a1402b8269013e1a246838642827f01b40f280990b26130c2648a4d072e378c34b868f06ee3b5c5288a4d090604fc2328a5489870a140f2806900da130c2c5c6b51dba14be17782dd0219039e04280e70d99130e0f283d10132164c10580fd06b7088c51f428583ca0f4404c8593074a03f41118a3f1b1604ec05b83051f260c5c0a88d6b14b5088e097864483cb130c0f282231379079604c84c3050e258c2868045042607941258281855e0aa41ad903d050a0bb41408e8a83cb130c109852f0132088c2c981e507421d5c3448a3e8a5f130c111820a8a2b29042328a468987085c0f28099074a164c3ab8a5b19ce1a5c3478c1b147e134c13481b31fae08bc17e8a8287ef092c6ac420b80da293a0f2c21714ea085c3b141699ade195a0afc12f02a6323c7bd40a388ca2842036c099031614541fb80a3010e057c0f2803d02d2015c6f1869905a617ac03681fd01f61baa0b4c0a302d2162c26141e581460cc40b4818b0132028c043886082d3062c04c80a3010e057c1fb851507a2092c0f2805702d2378c347869917e60b4c3c58dd30bd505a628a850d08ce062c04c80a3010e057c125816908e22b9c1aa804f050e258c1fb842907163f9416681450b423f7c69e86050b921a8c1058361131e31fa1c0cce919d5079628a818b0132028c043815f049605a41fb84670a1a0e04238835515ce07941f38c0f1b2228ba0f2ca171ae62842051c3f70a2a062c04c80a303ca16fc04a81690c02182c7d38cd30c8e1b4c7468a7f0a5e1932305cd4514cd18060c580990a2a16fc04a816903ca01a405183f708ce1cb453c41e581460fdc28a8467031602642df809502d2162c4dd89c113720e5c20781e51d1a271a2c5c5bf0a2a0254027818b013205a41fb8429020a0b34305814509261a8a051c3f70a2a119c0c580990a1a180402b85bf0446092c0b4847106aa2b9c34e83971bc61a3c3498bf31fae0f4426982690d3e028c206841102a2162a34eca791ae629fa300c51508ce026428685bf0446092c1c084711b7916fe0c5809902860e921fbc18b1afe16fc423846d0c020fdc2df818b1afe3454502457d98c219042e6857c8c030fdc04c818b1afe16fc043815f0a2a119c300884708da092c286847106aa2b9c6b98a288c03062c6bf83f70b7e119c236884714450e0612582131d0e0aa41c08d3100c20a122dfc4670a2a062c04c8d7f010e05a40af83f70d3a16fc0438601006a41cc04c818b10c305a45c846018132062c0438169141916fe125846d0a1a11c44308bbe87ef062c04c8d7f010e057c0b48515020a0954300888d059a03fc30586eb028a0afc05c8e8b01b61234249821507ee16fc398c545053d1a760c580991afe021c5714515828614545f38d151702119c28a869d0e622f9c4c08b711a8a28224c0c099145626040648baa8e631a740c5809902be14541d08b8108520f9c5f38c7d0e612f9e34e8a8497032dc434e818b0a2a35fc68a8b9c96e31a7404c851501922a12396c9c11f4e29b234ec5150992062c1cb84671aa235fc5418ed70d1e0c8a28ac1430a29168e1c5824708e205147f282cd1a7a168c2e785710ade327a2f2c6f30e5a1a7228ac099031605a41da8143031602640b48bb30bca062c04c815f02d229d428a8b908bcb062c04c815f04261792571c16908ce2ec2537c485006e080c7be4981807a41ca451cdc51749203615e8c448fe301a4693425184a22b8a3dec0ff18f11ea60228a6e8f2b30f46ef4591878a3f82289c5430a25161e16c880c8afb18d43d44517872e39ba0dbc547036d145666687f1090207f42c344a597ce378a0b4c3a502d2129428a85170662176228bc57d076611b428b457d876615f228bc51704c60f442968a1b14322874619840f199a1fc400384b30b2114561d985150bb2145c26145d992f20af228ac463076614542beca03006a0f447e28b9c8a2b145c50c8795143a090c28a808c89870cc450144a582d20e94029850d050e258c26184710a26129424a824b1ab233cc17482850b4113461cf85ce894b119c1d98fcf09a21292289c53b0a8214f481844a58a1a129451044d1885213441c58fe50f7a34f2268c3d104623872267cee117d6393a073c0e700cd130e23384711f9e11b42868bcd094b14ac72f445184d21b0a0b4c3a502d2246c15e416988a2164c0b48a69150a2a0c1d98e4d186d05a654283b302d2164c22884c907a229a451f89bd19a6081c208898088a3143448c845104963f7c2d0820b050a0ba46ac44519232164c214824707163f9469e84710b46173c29d85410ae23942215c39707a213246e343a5874a057c63b8b26874b293c0afce2b074a2e04233815e83930e5c01d84c9048a1224215415f998a057c19888a282bf33140af85d903922dbc1f38cab0d1e2fcc6dc81511f4634120e4c1c91a7e2de20e4c5d916e1057e2c98a7507ce296c541840f007e) (ReplayFast.packedGroup 6 0xace0008bb4853f00045868a1f01fa1942134c12d04c700d4819424181620f8c42a42238a6231ba0e5cc730119028e05181cb0766088c5c8422f8852021c79c8619085a0f8c2068e6884470ecc10986888397072c05183e10766010c05b80850132088c09d8baf1aee1be420d845f06363c440c3838f0af2328417787348447021c24e813302761dd43f087ef0fd63abc27284e90c6632343f98529065a0c120e5c0a3030b000435c40a3814601b450140a3810a028c0c2858b039601b450788eb083617dc26e838e8397028c2c58d67141906264588a18830b00042c5806d1429028e05181850312283c4fa8d77048a382418b8ffd0c7506160368f771431039e04280e70736156c26e8cc08147061409981cb093a359c4fa8599048a382465f86330c7216d4610813b142e225c27380a283971c842cf8d670266021404c86391842072c07381e9889a286a073c75100a202dc1cd84dd093615dc06e8ead0372039a0e5c3e307ea0fb41d58431081a0e3c39a858305ba0bb42bf821f1149062602b80351586021c222418580022ed40af8f771795057e0008d67143d04fe0a985ad0ca6197a066cc231d5d027e0998bf10076054c74c83b7032e0bcc0e5406d81fa199a006c749167a1dfa000c001001a35fc198813e801b057c12c815f106e057c09f8001019a027c03689f1001a0614572400d87a210440a58ea3001a27a20c2c0490272360c048400d9da600343b9415f827e00040368331149d04fe2528001800209640f48099027e057c09f81e907ce088c1598a3f00020acc0f48429027e098c1d0839700da026404280b702761bb40c48e25030a090421083051ab63e4c1ee8619062e131c0a88db90c82198c6b5822f122206c4228418583d20e5c269818484830f44491880d14be08cc76990131ac50626286809f013204ec13f80b7056607a409f8263072e033426981850e5a10841828f9308ca0f7418b8151138e35ac1b889b7105e06fc76e418587a232e4816413f800207a404f806d0132090402182c10b26061413485cd029e117c0c0813f04aa0b3414f897f1d1606241a4831d00be31a209fc3a50f0204fa134c3d115ee09a40a98c9b1cc506164ba8099016e04ec712818512f6203445341858276106c37c85cd07ba11ac22f8ba1030a0e548018866874b172c57542c185660e92120c09f000207a4066850d013226e44748eed140a31dc4f9827f04d23f8c1188f37029e12343f185f71a410006120800082bf34542c940018002053404f81e90002057c0668a091a9e2e943ab813915f5057e000808701320b0400081e9019a027c0af83e7106e28120afc001106e00041ea804903d2132404f817f12ea0e84066806d07a214344748a0502be276c09c8dff016e108435f838f049222ac27043d5810e02641ea82c1025607a4066809f1a9e281c502840f07ce10ac75189f287ab05340f4809f07aa0f9c5cc43d587a2027c0f484c9072e03341ea8d4f0272120c5cc83f90a2d0f565038da114090006000809f1739000604c83d5085200042c944518d8a1daa1eac3a503d2027c45182b39dda07a60f4824184c6027c286809904fe14b4418422382a63dec6ce8db8841709fc2ea883283d3027c5c883b3013e0334501413f98ee2da2066c13f041603340438d031afd033609f809f00da07a4066820b1496088c2be8b348447340c105413f981a082a066c0cd027e07a610583d104c63e9c3728d7e827f03341058397013e01b41e88b39099207a4043813f1afd07a6105806d019a027c59c80392096292a066c20b00ae3c6c31481e90c6a00e41e880fd0dde054c0a88c0b1e9625a404f80cd04461be46ff8ba28447082c4b4803907a203f4377815307422212066c0390132164c70f868d025608c41598bad0199082e120806d08a2082c1118259149909060368451013e082c5988223149a01a402582408417082c1ea84c308a240fc04a806d164d0f562618cd30c92082c11184511afe01b48398de707aa001c596885315c9130e22884a5813e01b4599420b88a2088c10544519d4e27ac11183a5813e29a2160c42915e5088e04f806d07a2114411188af1661088e0438099074a00d404f822320e617620f2c3710335027e0f284c30c161294160809f00da026432380c90496117c04c837f15f21cc2323c8eb0002284c125837e83cb182c2618a190986182c252809f03ca19167768a0c894b182c16084c3094a190e143872111de0fdc50e460b813e11440f242c1813e0794160845181fa0f44228419b81fa066a300c08702660652261c06909860b022e4c08d0b7f2fb476a44c38766129404c850d09860a0614383e104960a02261c09f013203245d944a5813e00061e88269209608f4002800119950b0626182c1094a027c0f28b6f1dda2de2252cc77013d0b0626182c108be027c2e5809f03ca2ec40ab901e8583027c25284c3049e17347ab8b6f05823d842408c2a8987027c1d98c7713ed1296261809f07661292261c099013e03245d98c6d013d129650e8e9f13ed079604f84c3010e02641d281e500da12941258847006a0f444a68c6104d21904361863501f63b741bf871b1681130e04f850d013201b404383a5094a092c143896313da0a060278213050112960f2809f013201b470b41e5813e021c04c83a5050e258c03681e50496)) (q (ReplayFast.packedGroup 6 0x414207ac45f005601b4143809904fe053c20d83dd08d61be457c8f551e2241442ea825b01ea400c0b681e90322097c44741e9916e101c45c416d850e026413f825f10e904fe0a981571635043e1f386e081db14cc29b8a3281cf010c7cc86c50596417418a409b97062a2c69f8bb880573a9c03680ed085208bc04d8133005611940738445027e054c13485ad04a628ca073cf231ace2882015c133085201b46b3802b048607a4046409b80da0a1c117842108ca026c4e18a9b01fa081c29b83b0813701b4117816d01da1084232809b01ce043c07e8003148d039e4da89c702a6062204dc099016e04ec1828f93062e0544073809b11c110860368287137a03f410380730c4e2fcc1d88ef10a662a4a1d8c7d51d5a314c40b416d80da08bc076816d08420ec42268429027e09a4216444d82661116143823508610ec60998287048610c479182431dda0ec41348465142d10c605b813b1f261f840a8825b1ff6072a210c0ed02da04cc11784210862284c4cd8a2a88633d2c6b08bc0885b3bb4509442181da05b4099822f00da090c046844d084210b45818f4b13c510b61348e73142110860b680ed00da04cc09d85330fdd0d666b38a1082db01b411780ed085a0d640b6810f08ca10820b6c099030205b21acc359085b29ec7a589c286b304ec05b8359060a3e4c18b8151013637d44dd4421938e3d2c53f43599bea26ec6b48a78845f0ecc11742538ca63de2117c0ed00da094c11781330eaa2ecc09987550266090c046863b183618cc1ac8afe845f03b4129806d027604cc2148287045e108430c85d50857096c3f0422f816e04ec712808500860a1c776822f093a1cdc5d98133048602342268b730a52080444443eb947e366c1dbcdc114e9094e0368a751bea2a120c4c12f02d61ab47bc40ed80da0edc0768a8103122f22073c39b09ba04ec376867901cd062612181888483137433c40ed81da01b404c83b71eee053c22f8181048222a4585825313bd090604c8181050e26f46cd8241040e3ab462987f4876f0ecc076c0ed07690ec645889dc81db01b407683b1151a2eec01e8d3f170a097c11a8d1d194618ec31983e318362fcc79c8b1302a60edc5fb80a087632a145d98099030e117c5858781179d0d661db8db481db03b40368a8104861b6c5d740ed88be01b404c8187030203b4121816d9b3614cc3ff40ed8086053c0768099030e0d6404c818100da05b40a9812d08d62a241d2c5350ffd05b60368287013228fc0b681810ffa11ac3ca88010806328c5cb8bf481db0fec0768ca086b3117c04c8187029e02640c0806d0fba054c0b6c15702da1eca0c3cae908be061a194c7cd1076101441c431f8ffe1fd414c87f8863b15cc06d42fd889a3aba129c243116105b65208ee9163102465008b9319662d8a036c091029a0c7410b816d00da028a0b6c2170122117c129809102da258c0368099030e060417e8d9b08d609944e38c0b152d09962c4826485fb270c6058a92830f021420d813d0df235dc1ee8187063e3c4417783eb01b60ca477f4253812205b44b1806d013211ac22f82530302366c5448589150a09962418531113e2fac44e4253810a106c09e86f91aee28dc1ee8187063e0bbc1f5416d842e05b20d9c15302ae2c220b6c06d02da01b4542806d036629d4048806d013224646578f770302366c4de826504a60ec424780ed12361bfc1ac42539eee366c120c0fd0f8d06ce22f80908273121411d870c81230e945cc806d074a29a441b82411e9601b41d28a69141201247a5875713b604e404881b304a627ca0d9c049027202441188c1f0d2e1a3c60d84cd0366323471082fd140d0e9603683a5042e2a021d2c217048201b454283a506461a3c1eac39715060f3c62e43d19506412454443a588ca2a241adc5b50a620cc62c48c5a84833a9c120831d80da29a2131cba104473f3c1114241848201b4131431b89be137438b4263842e05b2120c217048201b4542424180da0904131821714ed098e10b8262861f14c44694263848201b44b189bb01fa098c53c83cf1de2103c3208dbf000e34e2131c9bb01fa015c48b8003147a098c2108edd202a1a24756830e84c729647dc8037183a080c1314241842e01b4540821700da09044de42c191ae1ec4268424181fa0b04036824112320c6c2c58003147d0c6e07e80570132246c52d80e7183a28fc3168153025e38ca160c06d137a01b407e82650b162a0c1e7835a84cb296c01b8d5704061214131c6290cb224a2120c21701470004543406d80da2e7404c80c900da0904051806d143a117c01a80fd1a722f3a051c06d014609061d98bb2814701b4051413f93ca359c58940a39792359c50e402b979228740158bce813f04b46aa406d9aa2028c04f806d04822e4404c813f08d6117c5fa8531176d04fe09f8213175e054c09685ad0ca6065c123893e827f12745d7804302a604b4208813f16de03ec1228485195238f441280b112dd090604f80a315fd027e1d9806d8146027c036812d04c608f4046863304ca401a036c06d13bd027e160809f048209a450c424182a604b4208813f01f608f465482411c79027e096809f04c6286204fc153025a10442d6813f0ca603f44fb803b048a38242428e750c7618cc2da85b71826027a160c0a3058201b44f042f39ace278a160cd6713bd) (ReplayFast.packedGroup 6 0x54c088801f1d52000c5a680031696000c04e8ae4803f3ddc00f4111800627b204ec3cf013a0444320417f8b1214dc42e4157879e1c8c66f87ff098220020a9c3b3003d0246042841b071d007e00f802b012204fe0018b3e8123135c69d405f80062cca015c003149d007e22f805f0056000c00f8b31168a22645a1401f80be00ac00f8091046a1e3c241809b80062d32048c39700062b9459c8b3709060f3c2098c0306bd017e015800314a629346fa8a4a8057007c001809908d6117c70b80990302000c5298a4d14aa29443918264803f02640c3400380560964048801f00be026c001813f000209a209fc001162a359c4f34003800229144e28003151d026e0a6845f0122007c02f809b00020a7c5e8409b803e028a02fc3b300bd000e07e800280bf00ac12c8091003e026c22f805e81370acc000825301361d545e5409b800229143ab8a8e80bf017c048801f0132060410b809904fe000409f820b0279017e00f809b0002007c0488099030204fc235805f0dfe1ffc0a985e71009054e2fc85f510023b0c401409b814601b477682b280bf07a454e401f8056026c232805f1f96007c26b815308a614744098c110d6e093c10e84bc82a7135c66481571822140c1bf815282af122c664802700a239ac26b8e47075641942f0845712e23d4a0a9c24f066e0bdc63d409b80560964015805f00a239ac04c80910302007c26b8e470136055c23986ff071e26c48028c950bb61844660855710021fec1ed84030ff9026e23581b280bf0ed400fc02b04b20ecc01584d701220a0c04d846504de0dfc3689065088e116c22b84a100be0e4c00f8153192d007e0bf835906e21c4c00f83948727135c7238287049e0f8470786e7207109be04882830056026c23280431aea09bc7e584d705ee0e4c608850304aa0cdc2d883a502a60ec438e875909761d6a1d8c4d7013212846f08c9309790e9663d838f081a28fc57f8809160d0e4e015809b050611940218d7504de0bdc26b90650da212840138e25072a31ea17bc4d708aa116c1c782f71bc109be26b8e47049e304483286d108b6115c250805f004e1b9c712826f05510d6658b85151dda2c1204dc3b300560d641bf828301ea010c04d82fc86ff135c608833f0a050bf626b82cb0e7e0954707409b8056135c04885c50a0e140c11882550902045c38882fd071e2c1c540802702fe1fb404d80fb0ca10d661418473013202440c0802b09ae1714283850304620954240871105fa0e3c583874115010a0e22f802b0766135c723837f04aa173426b850308d61cfa0c4c4d708d606242dd844308760b2c63d828318210c162b78475093d0bce285838e82af054c0ab8d9b05e62c42139c2ab055e09cc10842fd81220fac17e8f1d17610b2e83286d11c1906ce04c8091030200ac26b85cd0a06419436881b30dfe0f02141c0d1054637820c4c4d720da1cfc2814175a0ca05c42c882e518a9057e0008a1e827b00045cf409182ea02440c480a302be02440368f77027906261d9813c830b106c042838f07e63c3209ec13d0122028c159809100023bb45e5413d883600ac0428099071e04f478686ed07e60bbc22f8f5482eb096401540918056096401584d7010a0e3c20d8e47094602640488051076626c4381850302db1714239409182da00ac26b8085071e106c2518175012211cc7928231030a3d0c1ac418593823d2c53c409182ea05b401584d7010a0e3c20d84a3012211cc792823104aa0bf46db8d2917f226ea048c02b09ae02141c7841b08461094251809902761bb40c284731e4a09540488f4b07ce367c4dc417582da00ac26b8085071e106c72384a3013205d409d86ed101a06241418eed17610a0e53a8d2914bd062601580f514da3bb45c9417582da05d401584d7010a0e3c20d8e47013204ec376880d03120bf477687988313296c6948a7482eb05b401584d7010a0e3c20d84a301ea2e444cd8a6882db00ac26b8085071e106c251817507662f1c0b68a80830b135c7238c2d049e40ec2c88e0f0ade37320bac02b09ae02141c7841b09462f1c0ba83cf02ae00ac26b8085071e106c540825f046a02843208635182a2eba0bac02b09ae02141c7841b094603d45cc416d943203f401a8d3881eb135c616847280db00045e5402b9d4e00ac07a81750002094c036818502da0624141826984d2287a141c001163a279c7918d611642119458d418980022a6452289c502a635840c4828282db00040b64185800200ac07a81751796028c5868e7303090a0e54a84651539094e129812f02662912129cdc3151d05b65478a2702da22c2105c25f0fed05d609d8c4f02ea3b74015825300d905d609d897d016e0214015806d01320b2c14183051f2605d41c9810d05fe0b24105804f1ab6138423f847703c5082e143825b0baa082c410828d851a201a141c099005601b414382cb0fd23ab4141813b01ea3c4412f80010fee1f8c0ab818d17b62a540cd8a2c85970ecc4be808501ea00ac16588ab074a13846ad43a587c600040518bcb1b3e2f42165c02b00da3ce4129c2870132097c105422f8a661e4a0b6cbdd04862a3a07ac14d005601b404c80f508be06042358001027e053c3ee816d045e22a41d28b20845f0e9454e41e996422f943c08bc482db2a640968b1c81eb01b414380990df211ac07a8c8508be))))) (q (q (q (ReplayFast.packedGroup 6 0x5c000806d01362f440338057006a05740008017001a267c58686b516fd01b603683b30147028c075c143000502861cb80a08147028c068c0170565028e00b800117aa35440154099802e04f2036c01702bd019e00b806c8057028c00bc02b0206000c01584d7002e119c23880d10132019c165871d0e4a12ec39540e589ae0442033c47108ce135c165837f09ae11b423384711a4a0b2c60885911e060ecc1cf80e5186a0eb4385833d0d9a070c06b80eb00cd0396238846709ae0b2c3a8402788e2119c26b82cb01e9005e12681170056000c238846709ae03442818e0f07660eac83286d1167605c42a683fb002e06ac0a34017802e009c001874301ca037c06c8f690e0d0936015823b849e383a08bc02b09ae000c23384710a06044683286d10381040e00184d708e240ba068c00308ce000c0a2802b000611c423684d7020606b40688c11066e140a068c4d70f06391c11d8f2d022e03440fc851d08ea04420abc5710cf9040e01584d70132000c0ab8503020611c412681af06ce1e9c13d8de0849b000c08283b48477013c24982cd0d4507c612a8d3c82af11c417e410382060ed2088c59509d6036a081c47109ae391c0818110828f1a2c3e0411189ae1cfc07ac24f1821027626b851d0cf63c9a015c003028603d40888bcf028e0444015815703e200d404e8b9c83e3000c236847103e200d402b8bc902ba2c2a0f8c003129e014411d8b7c82af04445424147822200ac1d98a1c8223055c0a381111736007c08881f1143504460ab83cf17de051c015811104c5084e7f486b282af2a0c0f88e4d02ae103c1e78147193a29a20f8c3b30055055e04d8a80828f00ac00181f1028e0ecc2388157143600d4028821316122f4c1fc81310b6a39d2109c429000608ec01a800d044e2e320abc003050e258c0ab8057006a05747e7824d128600341098aec849b014402b842904763d1c346865d0c6e03ec2ae8cbd0bd60eac0de4227899a08f42da85310bad055e0288fcf049a055c35289f714423d1c242853109f1055e2148003044e055c510424d80060a1c4b188ef042508ee7f28227810a04d405b89a1073e395c64841478056000c0f8847107660a1c11389631512246c2da821314de051a113c35b138d088e2428203047630020f8c02b000611b42388223179900ae001846700562ecc11381f10056094c126801f1721094e0158252844f00ac5d981f10056000c236822704a7000c236825308e2000c0828bb70b1214c42da82570f522fac1878b6e84af1ec446b839f0b9e051472b831c84a7000c2368bae849b093450042278006089c14389631316284c109894f16e9089e001847104a616242988257001a089c2d885b51fca396a12bca0f04ae3b845f58c47187a15b41878e6113e9095e50785b511d614c42c4828712c61ec446b839f0b9e084c2b788d113e9094e001828712c6263c50b800d04262dda126c8991421089e2388c5a84270e2c12380ff04e507c653a802b805603d62338002805700ac0f88213044e026c11a80f4844f000c30f82431e86089c2368b78844f00e473d8243194619743198bf301f60f8c7a1800301362f1c0278c99197a2c1a109c09901923b9c5ce420b8c52081c72241f18006119c0158003150a11b454083e71bc61a5461083d1022311c400140a1932a3e92015c02b0142044404c80c9172a2e72088cd5101432a14001846701363edc52e868f07aa2a02015c02b01ce04440018099019202845048a2b046a3d0c2318a2481430f3c01e800301320324504823504be347431d863318362fcc36f8d4b0142002c4f28151044e0c5c0f841119aa200aa07acf431791039e04d805f0005026e236800280572a140158df514d1017e082804f028a03fc16686871aea036c35180211cda15c43db837d1f1a2f0a015c00300561334001846d1a320e5c191868f1f4a119c68d402b850e258c1098d31020a1b640158021187611c4073402b8b0614ec2a3857f1e6500660a28e22800700040018b4f0032017c0158cf90416000c04d8bf91665026e02f80190056000c12b8b268057082c00c84d71c8e017c0018a4f057a253c59340198136082c001801900be00ac599824d189100ae02b820704be14cc167829b0cde19b4338866317e6157476d806e803f00d464582070f4100660018b4d000600641058a4f001a2c9a00cc00300322d3407a802b08ca000c00f89ed149e2d2401a8b33047a2d445f785330b6a0ee2015c003003e2d240888b4d0006015c0158035187218dc2ae85eb040e2cca015ca4b186e294200cc003169a082c02f80190055055e2c485b502ad006601a80570cce30e407d86370aba17ac0fe8053048e0b347f38019199d082e00180f513d904fe250906481eb0ecc02fc13f01ea096402f4153890e0bd202fc15300be000c6fa8b4c82a7085c07ac003167e03d4015800304160f9c65586990c7a3be459940f58006082c0a98b3f003e000c1f3802b18fa2b9425180f482a7000c04c81528417000c00f8b4883d302141428508836716d429884f082af14c446b41539c2e293a04ec2070c7d007e0a6801f0002000c5a7401f88be00ac0a981110006007c26b809108d63f2c04c8181006a055c5a5401f8056054c04e811100ae000c00f8ae51666081c2f586290c4e18d45f98c8b19322d6a04ec45f0056) (q (ReplayFast.packedGroup 6 0x143e222848d0a1e093c23887471822135c39d455b87d60ec41e74559847227ca1e7c50d088e020c23885e7079e288450185590ba6161c127838b055e087c1888589118a08e44fb4559899e35cc51043b1888e0ec423684cb07d6020c23883cf0bce1a9450f8cfb13ee133c2a8ca1f0a5a34cc51043cf84b226f21d8c447079e15442ad83b0879f1adc26b8287094e34941e7821d04021db429b84710535154626b8e47088e15442ac855b88da0f6e80283da8ab30a0c1ea85cd20a5154622384290d4a40141ed86b7079e058431c8c2109ae382c2d885030902351a1edc47101560f6a1c3c471070e051463f82c91ff2036c12f8249187e395c75f454d85d6018c307417d82fa3d721d8c259076114fe76f84dd0955095e7008c3f04ae02b47d582ac858317c42da85310b1216341604529847a166c631451d846a112a272c5e902fa139228bc12b15fa00aa28ac9ef200228a2285ce4b094d089e01a8227061d13f6009825089f310b446e82ce85cf135c309411985ce02943be860f023207cc01944eb86d20702274cd13187d139e70385ef09cb0da405644cb8176289a1edc4ab0b210206040808307f107ee1ed81bb03f6085c12843db87b6012c0fd43db842e012c1ed41fb89960ecc1f581fb059d132e1678d9706b1131e35086f08987393c25dc7b111ae0e7c72b44b1880e20a20e6c2ed0399082e12a820b1e6e3e4424983ca894b0bfc3e2400180022592067c001019d09ae000826a893f00044e9448d8002275223ec00115b911ee000893288eb000456b446380022b3a22bc001158911460008ab0889b000456044458002272a216c00115b110860008aa0883f000454f440980022a8a1fdc00115490fe60008a3887e7000449c43eb800227321f0c00112750f76000893c87b7000455943d58002273a1e9c00111c90f460008ab4879f00044e443c180022aa21dcc00115550ec600089b2874b0004563439980022aba1c9c00115a10df60008abc86f3000456a4367800227421adc00115990d660008aca863b0004556430f80022b6a17ec00115750bd60008aa6859f000455b42b380022ae214fc00115bd0a6e00089d6850b000449842838002238a140c001126909fe000893684f709ec43c88c1081222ea13dc27b10ee101c45e427b880a100c43e4273907220fc201883a84df09b4422885108121f42136c26d1096101c3e7426d880a100c3eb4269800219d4312839909960f4c335426592d60ad412d42639bf618e4384862a84bf008400a80d684af02ac13a85dd08f61c62128c001157d02ee05d8b99000228640238ad2849b011c14040bd84a23a942ac40bb943202f4126825300ba020c3d18045050e14343a58da704ba2984173827d00fe0bb416c81f307660e7425880bb03c6024c2408d5f0f1e2eba129c00115a502f650c824d1792094c02e82870a1a1d2c5308da705ce09f43d1874b03e60b84176805d1b4e1b2404180450f6e00cc12b825f071e13f405e425f8f6e02f420e8ac91f51095e022900a84a7000456e8001050e143413f8d4315720954130881e849b093411a82311d2e2a02126c2311d3608d44df420b8aa214fc2468908838f13441cf8ec48387107c2d2838e837b312c2418ff0836731c47bc41af8bb632520cac40f1c5d057e1278f13190616820aec1bd1d3a11f20a9cdf31e2d051e01d813d848a12142df808e822f05941368135071632040d7411184061d7c3148635120d040e20689911ec103d61cb8eb51bc503ae07e8074815f020c0574005840e03ac0028cee81d709842968207053633bc33880e78016163a071c1ff006e157432d81c6802708d401a83cd081e34ac68e801317f503461b885b8814712144ff400381c6000a050c7ef067e217a04dc4d71c8e1c0a04cc24704223c12036cdb1077a06ca033c41d1821015e04381950c020de2015c13306f1007e6948a5a802f30441828e0e801b0e5c66340038d0a3842000c01f0056015c01a8001040e3432000c017027a0034001801700560a1c4b1806707ee000400f894f16fd019e0008017133d00ae00b8001143e0ecc001c0d100ce01b401580351bc61a6431e8d1d0002000c00b800d00da00ac03380351bc61a641698cb501f639140fe80990dd618f46888b6c813300ac036803500ce378c34c82d31c8a07f47a182311e26000a036c0170006000403680670056015c00b80030002026404d814314c61e94538409b8132019c01583e7001a005c000809519da29c204cc0670056378c34a8c210d1e1a5c6098397001a005c001800108ce02640a18a9514c6103c7fa80a1098e16c40a98506813300340018467072e005c0008095152a103c7fa80a1098e16c48364067813600ac033803501323424105409b802e000c000809b0146019c01580170006000468b846d170d028e001800d08ce005c000824b08da11c45f08ae706aa3972036c14314f9019e00b80030002050c2368a8e8057005c0008bb5003e00ac033806d07ce028c65586990c7a353404c40a3802e00045bf409b88da2ef2033c003002e00042368067003e2ed41f38cab0d1e1a546108397001a000c233801700022f447d280a1098e16c475c406d802e00040738a1e8057000c00b800108da2f2a00fc003028600aa006c0eb002e00045ea802b001a01b400f8098801b000c233802b0146) (ReplayFast.packedGroup 6 0x984040803b13da026c26582351b1a18ec60d8c09036200ec4f686450076026c2d4849500a6363c4498777206a1d3417f8739116a21d420388b2822b00ec4f68115010203dc04d84cb14063a9c4e2848d046a0ec420883ff13bd0456040803b13da03dc04d84cb14063a9c08a89c5145a08d420783b0822b020401d89ed01ee026c2658a03022a28342d483e31436233c19c411581ee280c040803b13da026c2658ea7072e04546c286331b1a26f208ac081007627b404d84cb1d4e3bb44e040f7876a138c32140818102005c07b88e70cd103de68083b4813b0b1421f85a88103280c04d846b0292027407b8ea711be2384040820a81ef280c04d846b029203dc506809d046a00f460a86370d260e9c24085fe813b00ec4f680171d4e027207bca03007627b404d846b0292005c7538d01013b26dc4ff886513f900ee08a83b4802f02740b780f7002e026c2658a0300760cc467d8a1e807703dc00b809b099606ec10e8a0306ce1234100852d081e1dba00bc16f0076005c0dd83110b8a093c81b8e0f090208e424686f7011607f431d82a71836083a188c4150563161c2e2824f185a0e341588f9a82df005c0dd8ea707f210542e2809d02de093c616838d1f36161c158cf6f09b6087c1888cd082df3a9c1fc84150866271204ec465002f3a9c4de809d002e10cc127850d053614ac0dd85890caa08e41a688c2813b08e404e816f1406161c00b846701ee286428b803b011e18ec60d824f0376083c158416f813a119c07b80171432145c67d409d81ee11cc07b8a19007604547b88a0d1c521a947ad8dd6802f06ec0b78a0308b227b42338115075e12341278e0f002e027222cc16f140600ec07b845907aa12341278e0f0b623e840998e0b1eca0d9c25189de88b3062c0b78a03007603dc0dd8083082a132c47d88fd0b0e04cc12782b104720974018808f141a18ec60d847319b640742ce416f807603dc0dd8287047e026c24684cb146a05bc198808f0c7618dc234869308b23dd44f64459822a3bec506433182660cc44f640f788b203dc1d7c415143d03de219850b08b2117c23584151caa3a9c7ab8beb01ee36ec4e040f7807611642c381bb049e0ac412e85cd1ec23d5c0dc846b17d61204285845f010611b411c8f510cca30bc32d87671bde28340fe83ab075e05ec07b8da504f5142e22c841511fa19a222cc459091a3aa404d445987a619a4219cd43140510560ec809a86733a9c4de4331813604ac35281651c5202b481480211f02048a0bfc165015a40a47c0871e829314dc2968a34827f328c50640cd82660334219409b9406026c2328fcb02fe135c0a48503027e026a0a4c09b08ca280c2d8814906620dfc09fc08309ae04fa198c29b0a6e0cc20a4c09b08ce27b425183391a4211945018149053614dc3f741498136119c4f684a30672348423284d71c8e129c13c8415090214040a4839505aa37246a98a0c8293128c23389ed1a42135c7238a031fda107410e81490df510567e58c1104aa087437e43398136119404d846713da128c4ef8ea7010210544df812f09ae280c7e589c706e214dc2c488c711360ce419a850682ff05fc14d409b87d6026c1da441981060e3a1ffc4a31e9905a60998ce4817b119c05e8259149d02f623380bd13da2d3c0b4906b166502f60b48467166609341d980bd1c7e2cfc527802b0a3905a62338951049a020c143804712c611946e78b4f16a20ed4295858904b2293c0b4873907fe11642d4854101522c9c2c6801504721e2480d88c282d30a1c4b1846712a2020c285856f015a10646b78169207515be2338951050e258c6e7817d0b0e0bc405287688a17119c143896312a2020c2c080a908aa349426c824f057a39ac66080e10a1634d22adc203040e2d92126c55108ce156c18e83eb04b20fe409983b306b20f9c12687ab04720b3a2adc55107d6156c2b3c3b306b1156e12c83f908ce3bb47a18235078115462a8825907f2119c776831c8aa315441ac84670ab31c8412c83f9063a09441ee8dfb0c6e15743af820307ee0b3a2a8c25908ce081c1fc831d0a473a846fd45198262112a288c4650535143e01e80351419142e69b890e8a0b051c4fb445d899a1442227c5670b9d10ee21d87ac82e3161c70c827509be13740b884ab0a45108e1e28d0a8833020c1e285190386117220bc789079f15bc46b425784ea095a1d8ceed1cd232c45064149846a156204dc4d71c8e129c04d8419082e04dc2e188ed1b4504de26b808301ca1734281409b84b226f408a80830136129c80284d7192a169c61a8149046207642d4840d13da2764239860d0a06120409b8a071a8e27e20a4cc111c1e17140724137992a17440928a191d5e18cc31c86a10e12277c0aa8d7d089d04964508a1881371ccc041811508e6049404d85c50a15026e04d83af0775049608a812511da026a092c0150e66129c206825918221e2411883e3137a27b47348a18822b04542338a1a822b0fac0a48e290042045409b8124822b11c4223814902ca38a400a83b111de021405684eb078a108c81783cf0f1204542a88962879f0f141d5871f0a0a0cb428143b1810a135c25380e51c06140c196871e82930ec44b1850f079e11141e983d502a605221e7c3cf0ae211b4502450f8762111c214855b0a1e15c450583db87b6129a2b8c1d9143d))) (q (q (ReplayFast.packedGroup 6 0x6c5d080a3141a143c4d68c26814702042358ba111d211b405189ed029e0ce40b880831d4e3ddc7e782651a42225200dc46d13da028c23581690102006c16e82e9120a0e5429a814786e220f2051c00105720b8c16a810d1cb1006e23681b10fd202040a380ab0362314c6ee846d000211ac0a7833902d205c404180a1002e3a9c0e082f10f2a0b24185801b04b6013c79c8ae100421df200dc001003620a44168f0506820d2c41085fb062e16c405184f713fd06c60a380ab08da27b40a7833902e2000404080171d4e3e0c72c825b05921f847c38d2082d3005c0408a09067205c400081690d0635dc77f846b13da3b0c196832714660dc42c488b882d3005c4f280a1145623e447a808114120ce40418001029e11ac2768a3308da27b469088571fb6283432984970c6a05844fd4147802e051c51884d30102282413080a114560ce40b880011a8627ec0278ef313ca104c23689ed1a4205546e5865308d63f6c51941478102280c19c8a1f0a4a11b44f6870506e211ac510413f845e1d4207fc6b11ded001e12180010142051c4fb8e4f09022ffc36086cb0c7a001c047400d881e375a003c0071435000607f8169041e000409f8a0c80033a9c1fc80ff002e270c05089c10002271426481b1072e361c4da868313da00341f184830746319c34b41b19d4e0f8c00b89c3027e28343478483074504fe1f880fe800f001c7d940ff8672000426580ff02661a944f683eb010205fa07fc017143a0034121800109960f8c07f808f0c72308467581258142286a07fc0ff0002132c0508007143613241f183cd1b4103fe0008a1e801b00041f180a10102005c7538a07088a23a44dc89751412282c26483cd024a132c0d8813f141a072400689f3025604cc02789ed016e059477e80ff040104fe040844512ea3a9c4dc88e9027e04ac09989ed016e014471481651dfa018c100c7af015d06c60508081140e0f3400b8a0909923a9c4dc86a5027f3a9c04089b90142281c6d080070701003620783cd09920e5c01e800d1f660efc31e868f011e13bc1d4412587c602041f88a0d1d4e08144dc400187c60ce4000813f024a0fc44f681710401049609f83f1000227b419c813f07d605c41f181b10a6604944f681710362028447888f3144639a41de840d1eb6385420c824113f1083e1f18204827f0ce40b883e3027d000600080ed8102280a000c471076a288400b80ed0142000476c80831c320704770801708da083c5158a2307ea0b02107c0170b1212ec46c88cb0b62232422481a7113d000619c800107aa05a400b8ee9093d000619c8017093e02841b3817107c6103c238829b0a6a411c36386af0d26120400b849f053616d47708001064616242618a0c840302840408200835f40140d78c34840b05c46514201940e228450241b18142005c51588a1144905c60408017047a1a420b7c231058e1752090c3630242060a050cea7137a026c11e80a081ef04cc22540a188be026c233808108ca02845028a290a66162428a834d10b9028607b846713da05bc232809b0a6604cc046863b08d2081431c8c210c7a3c8c48188ff02e2143422388270fde0284195833b0b6e16cc495883513be0b0c208879707ca09a207bc45f08ca06c4506809b0102005c5d085b50a6216247e780f7058106c636d809a82e3117c04d846713da020422283d51e4614420b7c0811406026c23389ed02de123429986db141a3a3c69089df011a18ec31c83771842117c2658bfd0f2d05be23389ed013605bc69089df0ea617245068481195e1d4426583e30ee105be22f84cb08ce27b40998081002e3a9c218416987e228320a4c14907690266232858704ea02b476f845b1ba9020600b8a1d0132287c0b883eb02d2161c040828704ea32b417c80ad02de2834390803b08e6095c7008c17055a38b418181958276097a0b8c16f141a05c404c8a1e82e30a1c39083eb04ea0be412387e48133020450d8ea7137a05c447782870e4205a405d83eb0b0e020c0d88021002a008c0318195015a09c40fb83851bca27b409980990a0906560d88169017614941e683eb02a202941008a210b6a174c2c48195098e181a100c3eb00c605c447782870e4205a405d8587070611c415589ed0266091c28241b182d202ec0b88525081e0f3426483eb0106020461f80a91b4e1aec12e85d3047a288423880511f5227b401981330362051c66a89f70377091c3bd4171941a05be7538d51137905a60408a1b07d611b42358081076a052472a81691d860894770905505b6005477f877c82d328846b98a1e82930a1c390858708d6020c13a8cad05f202b400a83ef1dbe31543c4408181020faa08ac5ab0641020608a814901023a9c1fc814908ce27b40b4839b13be14c40b7845f07a905be2da821302d505a626f84dd1d4e0fe40a4801708be05a41ea85b505060f4c2f8801700a23f3c66087890a6216241e782c0829305242884169819228320a4cea704ea02ac65682f9015a005423289c71202115476f8d510832315418d8a0c8103161c13a80ad0be21154040411588be119c4f68ea70996026c4de8a1f02d204542328a20822b16d4293852881ef014425d84168137005c50e40818a7e106201dc275015a020c233847106d605c429040178076095400b403b8076005e00b89f680770ce407b8a03022a) (ReplayFast.packedGroup 6 0x4c00083b301ea0944296846b10ca0c3a009c50d000e09641fc80690166004c2968251016203d2009c31d06f203f403487d50fd23c4437c87ff02aa1022003c475000e017c0098f7707660004204846d08be0c741bc80fd025a055411e81ca8027004c12940078026001c129405f8026017c1ac806f08fa0e640a183f9019205fa037c35900be11b40a683f9019211441e0814d0295017e0c5801300be0d6403783f90192113422b809f083e061c11e8539074901be02f8013042e0534226405f80de0fe402f8ee906b101be009814d04a5017e009847d08c60534009847d07f234fc01e82fd046a022c651863b0c6e0f8c234869306be120402f81fd16d5017e009847d1eea11ac14f401380263a9c1fc401388ea017c00080af002611c4214830f0b6a0b045378513059d017e23a83b300dd004e23a80af07660c740008dfb0c6e157431d8c1b0026143402f8287047a1334116813e815f02bc1ac40599836157402c40af8192017a037cd5106b1017e089806f0362017c057800102e20df41e881ff019e039a057c0af06b1058e0a28105008602dc7d1902b1dfa38940b1876519ad02be0578061059e0f9c08280430852157c095815f1aea02dc7d18f092056059c0b18e6d0eca006466b40af87720f0408782f480bf044c03781b1047a017c7a183b880bf01bc0d8823d0852017c000879f06fa322c266863b06ee13d405741b180de118c0b8c3e702e2328a037c475076600040898251191618dc2ae8243006a14cc3a78207175211bc17d806f06a2089c2f8827f07c2399c1ba41139dda05c40d881c908c613340898eaf0c721c243198bf10c760ddc78080cf03de0f8c45081ea83df0b340278f390842236c0f5c46506b507260d881711d5e18dc2ae83b30f0e00020d8c1711d5e18dc2ae863b18363bb422b837d08f60a1426683b30002004c2868058810b10342078411071e02141fd417f9dd211320b8c23d046a115a0b4c08700d234b20a5cee907f104fe1f0805881cf091401a8e0911aa039c31b4139890a13cc09c4059847a00d4539875f0016016c02c82091c4208a41ab826a824b219c34581c08207215c1874061820604fc1d080610ed6052c0f581f307ce3d0c1188ac90552049209fc13f0296057e09884088297010c03082e505c20bb41758399020a33f43db844d1a7e0aca09fc06105ca0b8417682eb1aa61d542438399056604143db413580561d52092c3c11e1e0ee2089c3931e46118a07ac35908be11ac07a410388da0c7207ac379085a0c3c2c4852b0ba60334167848719ce1a5c31086a9098a18240fe836d01db093c15740b180020f74058831c81a730f439e40cd84960d5457390448167004c22f825281630fa400dc2cf040608e43af86290cb23524386401387c2004c1bc846700360c72040c23d08b9006e00080b100360fe401a8df90c72308431b855d026602cc04d80811aa2138c06683d10502098c0cd875f14e60d4c0fe8209014e1a248208420819b02c400d83f90166026c0408001006a37e431c8c210c6e157409982cf07ba09fc131819b0ebe29cc35a83530412029c82084088167020412840b180360fe404d8e9f0859029e67f8372814704cc1314013885a028c00d83f900260002051c42d0136006c1fc800104a2028c29280b1059e0914242820309f2029c7d986c081631494058830f0e4e3ecc3198dfb08e20c72058c5250be2133c2e985b5079a103c26485890bca181a051ce410992028c3198ed70a4a1c9a051c42909c637ec1dc85a307a2028c057c4710725028e2da8a6e8137028c000842d00360fe427e809a8147028c23a824f085a026c1e6840f088e000400d83f9006a134c05780f5077204cc13181031b2a1eca057c0a308ea093c000842d0136057c2d08f1308e20da462383cd081e03d46b983928147000423a824f050e15640af85a107160d840f88654814316c41188295085d026e23a80010aa20de2040c01b07f210b411a800119ea0fe200dc14b009a052c21681fb04b2000423182170286115c2288de30d320b4c751875f03fe0bf2003c14d07f100061f580070276000200bcda7073a30fa000c007016e000400b8ae101be0ae404d401780360ce4040800711de003c4f6813302e2005c75380a08137001c00088ef013605dc0b9801b0672020400789ed026602dc0b88083002e3a9c60b8065187e0e74050c04f0855026e05b80a9015a3b3400a806305760d8457080ae801f05fc6bc8165026a1ebc804400791de006c19c86a5000202040078145024a028c02782cd01be036c01082bf020e369c0548c3f20121d343de81510902026c50f825d0672006c3528081079a02841cb8a03000e2832050c01b01423d6c19c86a502e202043278cd913b5028e0a2833902e23a9c04080170855003e19c801b0d4a05c400080a10102005c4f689df001e28ac50384cd1b1a18ec1bb80a3027e2832051c0a10102281c00d83390d7a3632007c9ed13be006c0508f5b06721a940b880830102005c75381550146096c0768d8d1142033431d86330c7232a42d8856118362fc438480b1001e0adc05981131fb6065c18b831906da0d0c1a382c901a607bc1468db3045223dc2dc84d50dc5028e4f689df0672006c0008081009e0b345018d8d0c6618e45f8870911b5006e50c8169099a11ac19c81710102)) (q (ReplayFast.packedGroup 6 0x85c050845f150502c652783b7150102860038447014a028427385a70b4a1062050c217014202c405940a1806e085c51f8007088e02940508217008e00045438a89149e149426483cd08d62a046e0812f14ea32dc35580511ef6382c1f185b102723b1c3c48a5b0ad22fa428d40b3806e28fa058c155149d02960038587006e09d465680ad00c638ea050c0130be2111c10b805f0bce2a1c04fc5d31f9e411204bc5b5000213240de8a4f14ea05ac35986af06ee1a9c07e84f11aba102a045c4e10831020e802841880e330fc15680ad00c61d12026c2db1ae100de0038037019202c402f847104ea03dc143872105f2161c1c1809f010a1d940038195195900de00380b100be11c405080470002020c02a80710256013404580970d6a00dc5a68a4f164e00d41114037814202c4235805f01060154038812b009a022c04b86b5014a001c023803702662f2c74f8b78814b2a140998bc8811702c4235805f08e201c4095804d12a2246c099899280e302c41c68007014202c42388071008e000407e821708d6018404b829112aa256c4ac890d0b6208f40454097800e017c04182870e42032404f858705e203ec00a80210276388a038c13b000e02c40388471008e03242c384ad094a001c02382af0c3622b40594071800e08c4041805500be161c05882870e420324050809f008e02941c682ad03fa03e41088097000200dc01a871500e100de0008a8514b600dc11140f9800e011c16e8247043d03de0038047115a0bfc15640a5800e020c010805f0b0e12b40588061050e1c84064809f014a0a84151813b02460d94196861d05220bc4189886d10d612dc43440838276001c058808301ee017c30a851b0b0e12b40fa81b9114903de00380b1071a02a402f8471050e1c8403080c90142027c2c3829105e203e420c80f7123d03e600380c9084a04842738345060e1872041c00701620e3461f80a900be11c403080c901420a8404183410242106407bc47f03e9020e00380a90192028404f8587008e0c0c041821f0832014c0e8811f078d022e207808a80bf017c00340b1800e01840588275015a05940038047029211ca07ac2171511039e003804700022f3c5a680cf81fa37445ea40c9800e018c0b980a881630a1c4b18007008e02c40548021002a03240678c43076a11043c440cf800e02c405480c9002a027c03084731ee21e2405080211b26109472b8ee1071604944d181168193001c03080b10152028401080c9012211cc0678547022d033e00380a1016202a401080c900c2024423981170b4614ec24d40c980260f1423b81290b561382059c0b3110621c425c887e816702cc43784b510e502ce25b84c1110102c6003816500c2011c2398f77076902be295853116b90286003809f008e0184050817302ca02bc2398f571e1a0eac1da40a180c2001c12780a900c6027c05780b10192028405984728193001c0238ce1076a054c78640a1800e027c0548063015e093c0508507084611ca050c007013e02a403180af008e093c0108587019e0abc71680a08163001c04f80a900c602bc127802103b2161c056804705ba02c44d180c9043e0abc067c32712d90326009857f0bce008c00a80b30c0a3d1419981dc8167001c2118e811ee102c61278f61202902be00381d9008e0ac407c8f9b0b8a0e34148821081433fe4239409f800e09c40bb80ac813700d404786390e1218ac5a4408b806a3d9a042c00704ea0ab2041c0070b0e31a427085470aa631aa037c7d50f9a0a643e440619d1e001a013cf41000d006e00d845f004e11b40308b3700de3ba45ad406f800e004c4ac8957094e135c21d8d291655018600381d91aa22d6a02fc0470769009e236814d14a1006e00d8b53004e050c5454027800e26940138ba300be2f6412184830cee000421a8c051705017e1ed8006804f001c6a881d917b1006e1d083b5000e119c023874b00362cd412e8d8916a9006e00381d908ce0bdc36440138106001e009842d004e11b402f806106b2001c013825907f234041d9831d00360002030c02708d6001c01384d70122017c7e580610002117c0378d01195e039410e855b0e0101be0c0837d07261ecc29b8589113d01862b3805f804e11b4030805f004e001c26b809103020e8412c83f9063a0de4204818904a211ac081406188be009e009842d004e0d640378253004e0f9c030808506390186003825907f20f9c655869518420182042c00704b20fe401e84d708ce11c41bc873f19ee39e2037c25300de001c26b8467010a022c2d882550a0d022e003825907f200f482d406f84a6001c12c83f907ce32ac34a8c21063a018609980f7086e08c42d88e0e804f094c003805f09ae0ecc000806f010a01840458251004e08ea045c00704b20fe40458481092a1e74167408b800e09641fc84d70ea2304428183e301410186003805f09ae0ecc0008e47000e0af4030406f8002001c12c83f908ce119418e855903ca0c3a030c00704b20fe418e855901d60b3a02fc42d0027001c271850d0026018402f80130a1a001c12c83f904a60c741ac8133049a0f9c01e8daf06f1017e03783f300bd01be009850d000e138c030c2530766026a02fc4670316004c286800704b20fe4271825307ba0de41ac809b081e00f40308dd702c6057a009c46d0a1a001c12c83f9063a) (ReplayFast.packedGroup 6 0x30c1bf8e57007607f410e90350f76088416a8309022a05bc39a855709423f544338055005d00ee004846706fe119401d82bb05aa0b7c7cf83950ec100ee00980070012119c1bf8dcf0156119402f835d066a0e5401d81df05ba2e8439a84a10baa0a7202fc007062a01dc39a827905e100ee00980070012119c1bf846506ba0cd41ca81df05ba1cd425085d502d20a7401d404788ce2c0402384651dc212f202cce570689011e00480071b9e02ac81a87bb18a61d9439a825f08321154054402f805e00ee54d8a5500122e8429980fd0fa900de004825a804b004c1054009806e119c22f80091692001c0048037004a076405e4037800e00dc01d802503b2011c02c82b108e501660038013004a00dc143800912c6011c1da895112d500de1c58007007600942c38047006e087c0764037800e00ec2c38047076a0b7402c8e2d06060a1c4b18025006e136426d8cc100c500de003846d006e1064802805f00c7001c02880db01ba068479f405f800e004c01284190aea1e34660405982f6009201dc007008e0ed40098007004a027424a803704963dbc08a903708e60e2c0f84009800e0094023818b001200ec1da82c5013a05b201dc007004a002412580470002062c1438dcf076a1c8424a83f71e5e380c340810d02a237dc2bd82cd005a07f4721812b1b51002601d800908be01645bc40098076017c0048b7a80bf00dc5764059800e011c0008097031600d401b802b1bf6098c31b81510aba3bbc054403b800e011c1da8007012e08e40238001040600ec3af88870c5100ee04b818b010e00dc038802b051100660838018801300240034025800e0a1c02c89630b0e028401280971aa200ec4c180f519e100ee003805901420a1c4b1858708e23f3c0318cf118fe0b6c1c8803b04223eea01dc007002600dc02c80a1050e258c23380630b0e0454678839108e2017c01d8081017202143a883f5018a030c2688344810b001c23c890f084e1062040c00700b2161c143896300c6028463f8cf100a20062031c00700b2017c01d8467006e022a02fc46d00b30164031802500be119422f8b51015e001c0238001012e00d401b80811691017e0038025010a00dc02c8ae500be018c04b8047000200d40448b4b08260f345a4802b0a4a08f409e867f03762c9a044c007006e11ac044822520aa0b6c00a877c8113004c2f38b4b16a21494699408580b2018c5a740818056020202cc00700c6025c0128047000200d41438085133a13344cc8c390c76016431b408580be001c023800101fa161c28684ad012e009401a8037010a08f461c8e9f0c7618dc57683770aba3b543af8481096612fc727885b0fa502160038047000203f404b8035025a022431b86390aba1c245398055015205440c94009812e04b40238001006a104c3ae8155001101c600380470002044404b40638132018a012c02500e2119c5e74071800e034c0238001012e00d404286370aba2d34096807104c63b8c5394085800e034c0238001012e00d47558b4c80e300945e4845f179d0096223802500c700ec052402597aa004c22380251766018c5a680a108e2070404f8bd680c7001c02380251766034c04b8001025a03f40aa89af04c62f24657846b17d60572012c0371616001c2c3808501660a1c4b180251b9e05f4178845f135100964cb8007012e0a1c4b1808501ce161c05983a1010e01c413882f119e2018c6ee80a902a203bc0678e5309ce11ac1248855004a026a067c0070b0e0a1c4b1808500e209c41788ddd19e22f3c05980cf08d62f22038c007050e258c0428587015a118403840cf800e0a1c4b1808501ce011c0008b4d019e2f5a038c007015a011c0a88001012e01c40fe8b4d025a36a204dc0070166025c01b8047000201e404d40e7800e161c13a803b015a0be46bd80a4810b02cc5e48013000e02142f880f705ae0b6c01b845f009a1df40e080ad0042005413a80e706260c2c0928443087e2b82042c00701ee025c01b804700020214235845f16be2c7c5f180fd0ef1021600380f705b20b7416d8047000202cc1438963012e00dc5aa8b1317be398c1c1863b0c6e306c2ae875f1e3607f400582ad055e021412e82311ada2f7207bc00705ae0b6416e828712c60e8407ac46d070d02ce01b8097026a02cc069c037161502ce00380970262119c214828712c60e840508587016626ac1c38cf08167001c0238001012e00d40064097842e001c05981d9012d02ce10b80b2812f025c54240b3812e2a1400380b3008e246c1da80070026161c14387211b9e05f41788037022a160412782c9070a40741a184190a12136439740b39506001c059846d150e11ac0238001149e03f400985e71512174c29580d3208903365418a3f149e055405840b3950e001c009804700022a0c05984710bce2a242e980cd0a56411452d8c47111502ce003891b050e011c1da872108e60fdc1584097812e119c10b8a83012e11c407a85890076085c543809708e203d429884670076085c05085ed08da13241e685d301662a042da86070de637a43e18ec30f7d02866878006811715142a38549084e022a01dc03b000d025e0508465000e028404c80f901ee085c01b8047147e2a2404b8a80816302c451f40978a4a025a04cc099000d03e610b8a868143028410b8a8280e3001c01b807081ef)))) (q (q (ReplayFast.packedGroup 6 0x81c3e4406b80aa0ecc000820701fa003c0a487c880a3012c0098a8100aa0ecc00080fd175218a40c7800f09023fcc00784950026249449381bc80270ecc0008013040e004c02a83b3000200d40078481023e048410481e1092a0264028808500d604cc0cd82630c7618dc31c835306ee1574610806d014e29ca028c00f0766000402a801303c2123c028845f01110146043896300a206f40424051810e258c099826302aa19e4091401380aa0ecc00080350f220144009808480d7000401a8df918720472028c01300aa0ecc02883b3001e030c2358beb0d9e05c2028c3f112c6062c0de852f1f05002601a823f0011004e009845f00d6004c02a83b3000200d40c5800f0232014407d80730c5218bc31a84691cf614bc5c580d916fa11ac7bb823f02c23dd40968b1e81b30fc42458491180e03840a64051802601441f886f500aa062c0a780d9016b008405a81948233004c1f881191f06014402a818b076606fc16e82d503790466007801307e2014402a818b0766008c0ea8e651de61ee4054406b8026117c0e44013801e004c24a805507660004240806b16f208fc448406b80aa0ecc29180008027004c02a83b3000200d43af86290c6a37e45e440138766000464586370aba1d7c02a400980d60582003c009000e004c08c41e3801213a400341e18012156a0efc0130b550776272800683b30024307800683a70e1c00341d19e76001a0e5c423000d04de09b80068387004c0e141c78026071a0e4c401000d039600980e48383002417b41bf802636920dec013056906ee0048fb48373004c0048736836f004c2f341b180121eea0d7d009000d06b600486dc832b1df400341938e66001a093c009024d062600481be830f00243a6415b8012056a0c0c0130a1105fe1ae800682fb004c6b740f3802603ca0bdc01303ed05e6004828a82ef38a40034173894e001a0b8c009174105be7e1800682db3774003416b9af2001a0b4cda7000d059e6e7800682cb35ec00341639b02001a0afccf1000d0576009849882a73dc4003414d80260f2a0a5c013078505260048b3a817f004c05f413f80260eea09ec013073d02ae05580068273118400341358012314a094c01303a5019603280068247002457a4121801225ca08fc00912ed04760048ba4822f00245d5411580122cda089c00912250446004897a820f00245d34103801229aa07cc009166903de009838e818f004c06340f5801209f2076c0091475039e13b800681ab00241ca40d380122e42067c0090435032e0048220818b002410c405d80ba001a061c009043902f60048a56817300245b440b380122d9a057c009164500ce0098032815b02b400340a98152001a052cc3f000d02860bc8006813f0594003409d801229b2045c009149501ae31d806b0c6d015604f81430766000404580550012027c1d9800101160274534409f87660004045809b9d4e293a045c08b013601a4103809d813a001c00484670802003c1d5809f00be317c6298221061209b41398297109d027600384670802003c1d5809d013f2044407840508061f2440c847118790276004805f1676317c629827a8137022c00784810136125411a868d013a18da04dc09b169902760718b268137022c645863b06ee32ec007408b8116025c0098009001e119c23880e51742026401a8481047a14c42668dea813300245ce409780122cca045c009166611c400484670116003c5f58b9b0012119c0178d731741022e0048b9e811300245cd408580122e62007c0090116003c04480531c9e025c1d988a500be314c4528e4f010a21340f384af1ed5025e2b68c410101022e0038009011611c423283b3043a003c04488a50ada01443a88eb31e320b5c04b82d910b204ec0264097800e097c06b8fa90151022e00483b3043a003c0448fcf114902260038fd11e5612b2043c00912f101c6003800900e1021600387391b9e3b62041c2cd0101005e0038013002d0206003800903c635940da860e80e3078436a860e80c7001c004854c80bf001c03281ed187d01660048a6880ab00243da404780120b641728394805f004c003836b09d602b200ec2ef05d2060a007cea7001e0dfc0038009003a32bc02c84730156003c1d9802f119a04ec1c4803b0442218a017c00700120074657805908e601440558751001e03541d9802f008e15fc62086150c223c6418d82d7083232540d7811d036e1d82023c00700260ecc02880ab005e1d44657800f003a011c1cf813b007601546604047800e0ecc02880ab005e0074657805908e6003c3a882910c3a1c3c660813b007500be390802f008d01660a2800e808f34b4000400f8ea200240078471076601640288b01008e0c6a02cc0070832003c2358471003a0ecc0d780c9016e001c00485df0156391c1d68b0105e2388c7598c530979003e00787508077001c26e8082801f001c00e800f0a96137c20c85910b4e07e4255402f801200ba007c007002600ec00e83b3195e01441f683f508e638640078427022a0e3c02a8735057e0ae406b81ad00b1015600480478f762502007c009000e003c7248d0a8077004c0048007003a129c26b83d7087239242818473001e0bca00ecea7003900be16a82211f3d007600380130012119403087511dc2007423383b3000201441f683f50156011c09580cb01aa) (q (ReplayFast.packedGroup 6 0x962f885cd10ce117c0db80118be217347e580ea8013002406f80250be2173422f802f0022383c7028fcb01e6041610383c880230024031845f0be211b42e6801081bf17c423685cd018a117c06f8137008e06ea012c06b001217c423685cd1a76117c26b80630023041402380de801300242358170801311b40078235002211ac004805d08be04dc5e281e30e52328a004c011004a11ac11a800d001e17340538113131e2f140b981931c0a1eb4582848116ee04b407e80088227173433b8df1090217fc7028b8e804b0044235846d0b9a2d8422f80e51c090046008846b046a1734007846d168e117c5e9839712be134c130800d182a337431d8633165e306c6c382550bfe124c1158ae50a0e34dc18b8f0d02820f62008c46b046a134c1308113004a004422f8bd2822700340078f0d07c60614651898e804b00340078945160a009466e8af08023044c01a84d30021044e286846d001a0174054816903b2117c031818305da0612082c00f02a6065420d80508207054c0f140eb824a219c0db85e309ae05cc0ba8e0481bf003c017815310ce02947e580dd81960892049c06500ba386c36a830300d1001e05280a90082024c618800701de05cc08d819481ab019c6ed8a4e818708947708ec31dfe0132051c17f01a9026600681690b0a02a2043c17f010d019e23680388093010c0dc403b8086000201cc039035a119c02e817708e200bc01d804901762f2a024c467007211c40d6805d02ee02a4017803b0092003c02181050002017c028840d00ce00f46eb812b18321c2c2a2853d02de1a8a033c10500860004623846700ba05dc033858900b22a1c541853718e9019e54483e718fa2c3a01ccea700722a1401c8bc9013206b402e817702c2146408f810b008a019a04cc3e702c20562024c05d015205a40628041033a024a01dc4d70076325201cc039014601b4024403989c63a9c04c80c3014601b4022810b00ce00e2061c0a300da042c2718ea7001a044c0d78148814706b46d680c480cf01740bb816907ce0034082800100be1eac0af813112850126271800d001e0174021810502d2000402f8127019d00e60d684e30092058401c4049818a09747538d89020500e601e84cd0c620212002c00508ce293a002c0610009006e0338172800b119c03682351946117c22383e7003600145ab400d801a11b4171845f00720174574819480730034236846b05be117c16a82e301aa150c64482b9057e00e44ae8125088610fc06f4039801a11b423582df05aa0b8c81180d512c603f40c3806e801b028c02480c30256003c713854305aa003412c803908ce11c40d483fd191209ba01cc2d505c6408c3e780fd1292329c485400d9d4e0124061812b001e00344928ca7131100364b1800f1c4e012442485350146030c09580dd0072329c48e892d001a119449040dd92c6003c7138049109214d405180c3025624544c2898d006a0e04232898680930124051c05d008604fa024c00f0186389c16a82e305720afc024804f01ba06a48114049801e389c16a82e305720afc0a2902301ba005402480a902a203ac1f3891501462522075c963123a259c0758952828b0514061c00f1c4e153c17082d50aaa0ae40e08467028605ac6ba80db084e0054027804301f6014405480c3034606f40a683e7134e247430f8966829b258c424814d101d07060078e2705aa0b8c15c82bf01bd06fe27f80f681bf036c06f9023008506f64b1891500ea25820c3c05f00d105260b0814900ba03140228169030e06e608280008293133406c410b808a042c0a4419d830e067400041b1821205260a48000835b003c775416184623a6c04cc161047a02620cdc23500d902660b082350131063e02e8109002d04be2088dc1025e05446ec805d0151058602c82371509055e70d815583be07420a7c313204503ce0eb807e81df0b6c07780e901e600040e781b88157032405582f0829b0a6441c40b1801e02c20a5c30b2045020e027808281970b6416b80f4818b01740524071830e01c2034c0690195030e03480c480ff01a4061400180fe0002085c10b000104060808000821304240004149842a000203ec07d000104d6106800080f701ec0004105820a0002020c0410001010e0218000808b0114000405d80ba0002093c2dd03a504962f88124824714040f44005800a01b2090c7f100d9047e2418aee816b02dc05a4081810206da08cc00f02a5043611a806a81db08cc03540e1975201b206ccc4d00d9004e27d801281a7119c0e040c1887a055a03fc05d00fd028623380a115c9029e103806c8113003c4c1408786120352040c1c303b901ce229845b029602b2036c06b00d23ca2035c00f01a501560c58127020604bc0764053951234fc5db405182e60762025c063014a07640b4818705da0b6404080c102f5004e23b906e801f3a9c0098059076600040258207018601540c5800f00e63ab40b6810d18aa0c4c40a8819096a1fc2025c3b30002081c02a818b01fa012c3ea8ead026a205a025c05300aa0ecc00080fd175218b43848051001e125400985330a6e012c5218a9b18ca119454940538766003c2478053010e01ac0d6806d036219e2043c0550766003c247818b171614bc33c40738766000402a80fd001e01b462f87d720421f4c25a87d480db0ecc000805501fa) (ReplayFast.packedGroup 6 0x6c009804100a62dda020c005001205c47768d3f1711006e00289a28027011c02082cd06da006c67181df0025006e004801b008e0104001800d03160144025841d08e5012e12a82cd009e003470d90591822012a028c255059a013c006836d02e6014200dc009008e010412a82cd009e0034007836d0492015400d8013018201460c080511c36012a009cce304aa0554190805d00261e6a02ac0090006062c239405184aa0b3482b83410302055a023c0090006062c0308472808300140048003009e3a9c007804100c23b7479c8bd302c20f8c73680471142328c5df4047800a058405b800f14fe2a6c06484cd01b2063a020c039000500fe002800f176d00e60028ea7001e00e45db8005001205c47768ee917bd00e60048005001e29fc548812f148d00d6004800514fe2a446e08a46805f0554671402d80122eba00cc05d01d20762001c00300320024002800f004b00e45db401988e2000a005c00f14e9000e04d8097046a006400780250d1a18dc31d8c1b1826251c4a5803500062c940ff8d2300ea038c00582fb038a159433a8e67069e0d443c2400380120014012800f012e08d400c8b410d1a18dc2ae89471296029c07085eb01f60bec02d8edd15ca000c3394025800a002404b8019046a305431b869318523c2c33b84811bc62d645aa85c71651006604b836d00320094014c005002a017405480c50052010c5a885c508ca018c0658291016a005a014c00901a611cc2e28d411c09009600a80090032025c01e80251fee2d52012cddb012d008600480bb16ad006652780410c9500560078b3e80270b9416b8068800b17c40028231002605847078029004a001400a80210052006406240298be200140408013002a0084036802d00da00140098015004208c40148e9b00ca0dc4039883c805b021c0758104805300242f88005002a008423940238146021c185803a80430024007803902c20964016401580260014118801502c2383c04980a502d2008a00cc013000a08c42f881611c1e020406580a310cd00560028231002617c40b08e0f092602040108019002a076c05280a903b2032c0148047033e05dc03b40298be2322430240218be200140b08081002608c4707805f04ce076402e81870612219a00cc013000a08c40b08e0f00c617c400c81d900421e6c36b802f060200a434380a2805f17c40174019800a08c40da8e90802717c400982d9190e0064023802f81021812009c005005e08c401f8c51123600140b0813d0be208c401f8055001e004c00c800d1d0a048c028817d02050156608809303b10146004800d003611ca017c005033600140868009007e0014118800d0be2014402a802f02220584608801b01c9015611a800480a300f402e80a9000a00642d88051046a0f9c63e8e7901420452028c5b100e100fe0048019000a003c028802d02f206b402e80a902a2019401f8055026606cc70f405580a2296c01f8233000900fe0048019000a01440328179001e00b42d88071017a00fc24380091ce2416c02a840f00c20272038c03d02660f9c7188cc280cb01940458239015d019611a823314910146002825902c100be00480bb020d00660048005001e00e40a18019005b01ac076823514b100662f8800508ce08c400c8177013e008403280ad02c2072c77e80f50596304200cc009000a119c11881610b7a006405481d1034200b40c08427034e0f7c0ae8340805b00141188161003202940b48c110047013c0384019800a08c402e8023002a00847828019030d0016016807d0be20cbc002817f0356069c0c4825f015100b6016800508ce17c401788670012001423385f1005e00b401c806b188e014428f881b05322102028c5f108ce00bc28f86030bea210a016c5f11d8600142f8846701861812002cea7012201f40798061005a036c02880f7000a051c03640058012003c0028a4f054a2b945a08e1300ae419a07bc06d001e14d40398371000a2d12039c5f1108217d4039884280a301f404880db01e617c40398867044a0b641898ee101ee02a422a805081ef008400a87ec81b7002400785f1067e0cf407b8325190e036c12f82d904920304028844e81ef17c407980730c0900b62f880730be200b402e80a9018a059c00680f710ce034c02180fd006e06c40b140f78be200b407b8866805b010c01640f780ba02a42f88455037e00240e380f681fb002429d85450b9d03ce00485f108e5030e74487a7015902462f8807d010e0cdc051830d0616024401d80a707910246039800908e501f6048807d105902462f88081805e01ce039808080fb209c2fa85f90bfa20a44108617105501ee0078bb280ef05541a44009835a11b4004402d987a311c0004009818605b402e816901520314007800908be11ac03d807d1ec630f404880e903b21374366802d1de6063c62b807681d307cc36640c388be0724235805d0152002475380c3006e03a402280ef0329030e00481610f96208c06184b081d300247538edd006d037e02e849d0252011400040dd846a0dea008c0e920450026235801100120964544402581ba0312008c0f3004a037c23682590012293c07e85f108be0044623806d00de018c0a740f3804a17c423680eb861a028a012c46d04b2002406f8a4f01fa17c42e6802502b6052c2f8845f005e1f6c3eb85f30fb1))) (q (q (ReplayFast.packedGroup 5 0x11c4006800f004201940b982e7035a00a2007c00508e2025c08c8005035a11c4232800701a9003608c81ad000a11942388007149d001601f8067003600147538074800b003400d803f000a003c7538077009a043c034400f801a096400d803f000a34a4026400d803206b4051801b008a06c40118095005a003400740238142006c01f80051d4e362403b401b807e006c020803f00ce00146948050803700640d68043007e019c00281b10036018c01b823507ce003401587aa803700640d68043036200fc0338023000a006c006803904aa08d403840a382a200d2050c25d0031027e08c8168806b04640544019835a0312006c00d0031003e00780348137003c3304009801e00240664093801202c2048c0090175015e004800f00ad022e004800f0cf9000e0018328810f003462c4085801a05ea002c00502e101e60048078810300340b2407f801a04e203ec003032d01de0028a9a80eb001452a4073800620fa038c003104101be004811c80db000c41d4069801200145484065801203e2031c00500122d6202fc003033101760048bca80b70034178405580120212029c009150101460028b2e809f0024059404d800a2992025c009165100de002895e805f003c53c402d800a24ba012c00f0059004e004800f000a11c40124011808604040c74003805e012c03f806d0006062c1b6805300a2004c008804e802700bc025807f06da01b41478121040e004c0078037009a12d425e8815060a12a201bc04b005e01fc0368ea7006e012c036802f040e01fc001836f0026138c2e2881b0c22158c764881d0c46165c37480d080230b2419d87df031a064418f801100dd013e027806c80a701b41498297102d01467de806c806f058401b8fbc809701740548169008600bc00980030316014c028813b00960154000404b80ba02a402f804b019d014e062800d0592014c02d803b00be033a02dc05d015205a402a40518012014402e80a902d2010c062802f00260034007800303161a8c084805300ab11947b140538086017436681cd00310146021853b05a2014405b813b0192063c06b405185a2004c2e0853d00ba02a4021800303160db40e8834301de11940ca404f90160a6441a404d80da206414c885c80971194026402f801e3bac1b68013005e0584027800d0006062c02e80c50362007400c804b08ca078a025c05d015205a40628013001a003c001818b08ca058c05a8f6301de037c01d90611849006602e81690156006200ec00900ba02a40078e6d1e72119400e404782c21b6c0048bc8805f003c0a982cd0b8a415c09d802e802700147538a89000a05c4001800f1d4e) (ReplayFast.packedGroup 4 0x560018161000e000c050803d011e18ec60d801500de3e240274015800e000c006803d011e18e461083e71dee069405c8489022d003e0648000801b0184000c00508e23a9c0018007001a015c000800b81360054004c0070146006c0464001801a022404f8019023206b40038009001a01ac299800b008a003c02b81b1003e0bac09a80e703e60214000808301e2031c05f8ebd0fcd007e08c809f003200d40d680990102016c04380b501de00ec43d88bf20c216ba007c1ad006a042c03f813500910036004800b0db6001a005c00302c100260018161000601ec001800700ce01e43d583e7008d001e75381190146001c01384670125001e75380070142000c04e802f1b122a4a003c00b023200640d680a30006027c0298067008602d401981f31236004401d8093150a032407f87651c6d000e08c8005035a11c423280070006002c08c8005013e00640d6847108ca001c001800d123600240648043016a02140d8801e801b046400281ad08e2119400380590007000c02a80a3000601ac0068133003638d2001c0a3001a003c00181331df2006e638807c800706b4048805d000a028c007800d02e6347c173865300be001407d8465039201b4203800300e615ac045400f804a028c006813300fa3cd4329400d800a11c400a81ad000a)) (q (ReplayFast.packedGroup 2 0xe001812b035a000408c80430d9a0734000800f023206b402180b70022388c00b4003800e3a9c00180130015001e0038e1f0c721c2400a80090062004c051807d0095002600a8007000600340098e1f0c72308400483e71dee06945ad84891655005600980031d4e001c05180151c3e18e4384807d01b9) (ReplayFast.packedGroup 0 0x13e003c0008019035a004c0028003008a02dc0d8801d0109))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24965 : (runProg 6 (evenMask 217) (s24965,get4 s24965 0) p24965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h52 h72 h74 h85 h94 h99 h102 h103 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4781 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z1002 52),Z6819,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R (R Z2221 u99 99) u108 108),Z3277⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z5048,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1198 u85 85),(R (R Z7003 u35 35) u99 99),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2541,Z3575⟩,⟨⟨(R u74 Z593 74),Z6026,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1421 91),Z7356,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2797,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z772,(R (R Z6534 u35 35) u99 99),Z772,Z772⟩,⟨Z1640,(R (R Z7538 u35 35) u99 99),Z1640,Z1640⟩,(R u121 (R u91 Z3038 91) 121),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4802 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u116 116),(R (R Z6855 u35 35) u99 99),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u101 Z2317 101),Z3326⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5367,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1228,Z7058,Z1228,Z1228⟩,Z2592,Z3666⟩,⟨⟨Z660,Z6082,Z660,Z660⟩,⟨(R Z1499 u85 85),Z7397,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R Z2856 u103 103) u120 120),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R u112 Z807 112),(R (R Z6598 u35 35) u99 99),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1712,(R (R Z7659 u35 35) u99 99),Z1712,Z1712⟩,(R u121 Z3137 121),Z4676⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4857 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z6927,Z1108,Z1108⟩,(R u112 Z2368 112),Z3384⟩,⟨⟨(R u74 Z491 74),Z5485,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1307,Z7112,Z1307,Z1307⟩,(R u52 Z2665 52),Z3810⟩,⟨⟨(R u94 Z707 94),Z6240,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1547 94),Z7447,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u121 Z2933 121),Z4122⟩,⟨⟨Z898,Z6726,Z898,Z898⟩,⟨(R u101 Z1898 101),Z7760,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u94 Z3197 94),Z4730⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1152 21),Z6956,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u112 Z2464 112),Z3517⟩,⟨⟨(R u74 Z511 74),Z5956,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1384 91),Z7293,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2748 u85 85),Z3868⟩,⟨⟨Z744,Z6362,Z744,Z744⟩,⟨(R u91 Z1590 91),Z7488,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2952 57),Z4254⟩,⟨⟨Z932,Z6773,Z932,Z932⟩,⟨Z2112,Z7842,Z2112,Z2112⟩,Z3251,(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4785 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 Z1009 52),Z6826,(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R u44 Z2239 44),(R Z3289 u48 48)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5082,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1202,(R (R Z7008 u35 35) u99 99),Z1202,Z1202⟩,Z2560,Z3616⟩,⟨⟨(R u74 Z605 74),Z6040,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1425 91),(R (R Z7365 u35 35) u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2804 u102 102),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z776,Z6558,Z776,Z776⟩,⟨(R u94 Z1645 94),Z7556,(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u52 (R u44 Z3069 44) 52),Z4502⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4810 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6873,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2329,Z3352⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5405,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7070,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R Z2642 u116 116),Z3727⟩,⟨⟨Z670,Z6094,Z670,Z670⟩,⟨(R u94 Z1533 94),Z7405,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2863,(R (R (R Z4036 u8 8) u72 72) u120 120)⟩,⟨⟨(R u112 Z816 112),Z6664,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R Z1737 u38 38),Z7677,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z3144 121),Z4692⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1133,Z6932,Z1133,Z1133⟩,Z2401,Z3390⟩,⟨⟨(R u74 Z497 74),Z5750,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u94 (R u74 Z1345 74) 94),Z7117,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,(R u37 Z2703 37),Z3816⟩,⟨⟨(R u94 Z713 94),Z6310,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1551 94),(R (R Z7455 u35 35) u99 99),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u121 Z2937 121),Z4190⟩,⟨⟨Z907,Z6734,Z907,Z907⟩,⟨(R u101 Z1903 101),(R (R Z7784 u35 35) u99 99),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u94 Z3202 94),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4905,Z141,Z141⟩,⟨(R u21 Z1164 21),(R (R Z6973 u35 35) u99 99),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2471 112),Z3525⟩,⟨⟨(R u91 Z544 91),Z5984,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z7305,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2764,Z3879⟩,⟨⟨Z754,Z6380,Z754,Z754⟩,⟨(R u91 Z1597 91),Z7507,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2974 121),Z4292⟩,⟨⟨Z936,Z6779,Z936,Z936⟩,Z2148,Z3259,(R (R Z4760 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4791 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1026,Z6843,Z1026,Z1026⟩,(R u37 Z2285 37),(R u112 Z3296 112)⟩,⟨⟨(R Z294 u72 72),Z5091,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1210,Z7026,Z1210,Z1210⟩,Z2584,Z3633⟩,⟨⟨Z628,Z6048,Z628,Z628⟩,⟨(R u91 Z1429 91),Z7383,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2815,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z789,(R (R Z6578 u35 35) u99 99),Z789,Z789⟩,⟨Z1649,(R (R Z7643 u35 35) u99 99),Z1649,Z1649⟩,(R Z3101 u108 108),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1095,Z6881,Z1095,Z1095⟩,(R (R Z2351 u38 38) u48 48),Z3359⟩,⟨⟨Z406,(R Z5414 u120 120),Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7079,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u52 Z2649 52),Z3746⟩,⟨⟨Z680,Z6121,Z680,Z680⟩,⟨(R u94 Z1538 94),Z7424,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u52 Z2870 52),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z830,Z6708,Z830,Z830⟩,⟨(R Z1763 u102 102),(R (R Z7736 u35 35) u99 99),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3158,(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4880 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1137,Z6941,Z1137,Z1137⟩,(R Z2406 u48 48),Z3469⟩,⟨⟨(R u74 Z501 74),(R Z5857 u120 120),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z7136,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,(R u37 Z2714 37),Z3823⟩,⟨⟨Z724,(R (R Z6316 u35 35) u99 99),Z724,Z724⟩,⟨(R u27 Z1558 27),(R (R Z7460 u35 35) u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2942 121),Z4206⟩,⟨⟨Z911,Z6743,Z911,Z911⟩,⟨(R u37 Z1974 37),(R (R Z7789 u35 35) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3211,(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4948 u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1182,Z6980,Z1182,Z1182⟩,(R u112 (R u104 Z2481 104) 112),Z3547⟩,⟨⟨(R u91 Z554 91),Z6010,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z7319,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2774 u38 38),Z3887⟩,⟨⟨Z760,Z6392,Z760,Z760⟩,⟨Z1626,Z7525,Z1626,Z1626⟩,(R u121 Z2978 121),(R Z4300 u120 120)⟩,⟨⟨(R u91 Z971 91),Z6790,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u74 Z2161 74),Z3264,(R (R Z4765 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4796 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,(R (R Z6850 u35 35) u99 99),Z1036,Z1036⟩,(R u101 Z2310 101),(R u112 Z3306 112)⟩,⟨⟨Z300,Z5180,Z300,Z300⟩,⟨Z1219,Z7034,Z1219,Z1219⟩,(R Z2588 u116 116),Z3641⟩,⟨⟨Z645,(R (R Z6066 u35 35) u99 99),Z645,Z645⟩,⟨(R u21 Z1467 21),Z7389,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2847,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R (R Z6593 u35 35) u99 99),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7654 u35 35) u99 99),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z3112 57),Z4548⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4850 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1101 21),(R (R Z6892 u35 35) u99 99),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u112 Z2356 112),Z3376⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5461,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7089,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u52 Z2656 52),Z3752⟩,⟨⟨(R u74 Z702 74),(R (R Z6134 u35 35) u99 99),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 Z1542 94),Z7431,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u57 Z2929 57),Z4054⟩,⟨⟨(R Z878 u85 85),Z6719,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1880 37),Z7754,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z3180 u30 30),Z4722⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z1141 94),Z6949,(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u112 Z2415 112),Z3489⟩,⟨⟨(R u74 Z507 74),(R Z5870 u120 120),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1380 91),(R (R Z7143 u35 35) u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2732 101),Z3835⟩,⟨⟨Z735,Z6332,Z735,Z735⟩,⟨(R u91 Z1580 91),Z7478,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2946,(R Z4238 u120 120)⟩,⟨⟨Z925,Z6764,Z925,Z925⟩,⟨(R u121 Z2100 121),Z7834,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3236,(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4958,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1194,Z6996,Z1194,Z1194⟩,(R u121 Z2523 121),Z3566⟩,⟨⟨Z560,Z6020,Z560,Z560⟩,⟨(R u27 Z1399 27),Z7338,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2779 u38 38),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z765,(R (R Z6460 u35 35) u99 99),Z765,Z765⟩,⟨Z1631,(R (R Z7533 u35 35) u99 99),Z1631,Z1631⟩,(R u121 Z2982 121),(R Z4354 u120 120)⟩,⟨⟨(R u91 Z980 91),Z6801,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2171 44),Z3269,(R (R Z4773 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4782 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z1005 52),(R (R Z6820 u35 35) u99 99),(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u44 Z2226 44),Z3279⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5051 u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1199,(R (R Z7004 u35 35) u99 99),Z1199,Z1199⟩,(R u52 Z2553 52),Z3613⟩,⟨⟨Z596,Z6027,Z596,Z596⟩,⟨(R u91 Z1422 91),Z7357,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2800 u102 102) u120 120),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z773,(R (R Z6536 u35 35) u99 99),Z773,Z773⟩,⟨Z1641,Z7552,Z1641,Z1641⟩,(R u121 (R u91 Z3040 91) 121),Z4448⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4805 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u116 116),Z6869,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u101 Z2320 101),Z3339⟩,⟨⟨(R Z326 u5 5),(R Z5386 u120 120),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1229,(R (R Z7059 u35 35) u99 99),Z1229,Z1229⟩,(R Z2593 u116 116),Z3668⟩,⟨⟨Z665,Z6084,Z665,Z665⟩,⟨(R u94 Z1527 94),Z7399,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z809,(R (R Z6600 u35 35) u99 99),Z809,Z809⟩,⟨(R (R Z1733 u36 36) u38 38),Z7673,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z3138 121),(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4858 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1111,Z6929,Z1111,Z1111⟩,(R u112 Z2371 112),Z3385⟩,⟨⟨(R u74 Z492 74),(R Z5503 u120 120),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R (R Z1330 u10 10) u30 30),Z7113,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,(R u52 (R Z2670 u36 36) 52),Z3811⟩,⟨⟨(R u74 Z708 74),(R (R Z6260 u35 35) u99 99),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u94 Z1548 94),Z7448,(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u121 Z2934 121),Z4154⟩,⟨⟨Z901,Z6728,Z901,Z901⟩,⟨(R u101 Z1899 101),Z7767,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3198,Z4731⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4901 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,Z6957,Z1158,Z1158⟩,(R u112 Z2465 112),Z3519⟩,⟨⟨(R u27 Z518 27),Z5958,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z7295,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2753,Z3873⟩,⟨⟨Z751,(R (R Z6366 u35 35) u99 99),Z751,Z751⟩,⟨(R u91 Z1591 91),Z7502,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2953 57),Z4256⟩,⟨⟨Z933,Z6774,Z933,Z933⟩,⟨Z2117,Z7847,Z2117,Z2117⟩,Z3252,(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4786 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1016,Z6827,Z1016,Z1016⟩,(R (R u44 (R Z2249 u36 36) 44) u48 48),Z3291⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5084 u120 120),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1205,Z7022,Z1205,Z1205⟩,Z2573,Z3619⟩,⟨⟨Z608,Z6042,Z608,Z608⟩,⟨(R u91 Z1426 91),(R (R Z7367 u35 35) u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2805 u102 102) u120 120),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z777,Z6560,Z777,Z777⟩,⟨(R u94 Z1646 94),Z7558,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u52 (R u44 Z3072 44) 52),Z4506⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4811 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6875,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2339,Z3353⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5408 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7072,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R (R Z2644 u99 99) u116 116),Z3742⟩,⟨⟨Z671,Z6096,Z671,Z671⟩,⟨(R u94 Z1534 94),Z7406,(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u52 Z2864 52),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u112 Z819 112),Z6680,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u100 Z1752 100),Z7679,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z3149 121),(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4873 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,Z6934,Z1134,Z1134⟩,(R Z2403 u48 48),Z3441⟩,⟨⟨(R u74 Z498 74),(R Z5832 u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u74 Z1347 74),(R (R Z7128 u35 35) u99 99),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u37 Z2706 37),Z3817⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z6311,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u94 Z1552 94),(R (R Z7456 u35 35) u99 99),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u121 Z2939 121),Z4194⟩,⟨⟨Z908,Z6736,Z908,Z908⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7785 u35 35) u99 99),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u94 Z3203 94),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4916,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1173,Z6976,Z1173,Z1173⟩,(R u112 (R u104 Z2475 104) 112),Z3539⟩,⟨⟨(R u91 Z546 91),Z5992,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z7308,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2766,Z3880⟩,⟨⟨Z755,Z6382,Z755,Z755⟩,⟨(R u91 Z1598 91),Z7509,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2975 121),Z4296⟩,⟨⟨(R u91 Z964 91),Z6783,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u74 Z2150 74),Z3260,(R (R Z4762 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4793 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1027,Z6845,Z1027,Z1027⟩,(R u37 Z2291 37),(R u112 Z3300 112)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5098 u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1212,Z7028,Z1212,Z1212⟩,Z2585,Z3635⟩,⟨⟨(R Z639 u5 5),Z6056,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1430 91),Z7385,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2817,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R Z6580 u35 35) u99 99),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1650,Z7647,Z1650,Z1650⟩,(R (R Z3102 u108 108) u116 116),Z4542⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4824 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1096 21),Z6882,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R (R Z2353 u38 38) u48 48),Z3372⟩,⟨⟨(R u1 Z424 1),Z5423,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7083,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u52 Z2651 52),Z3747⟩,⟨⟨Z686,Z6123,Z686,Z686⟩,⟨(R u94 Z1539 94),(R (R Z7425 u35 35) u99 99),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u52 Z2872 52),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6713,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z7738 u35 35) u99 99),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z3166,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4889 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1138 94),Z6943,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u112 Z2411 112),Z3470⟩,⟨⟨(R u74 Z502 74),(R Z5858 u120 120),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u27 Z1377 27),(R (R Z7139 u35 35) u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3824⟩,⟨⟨Z726,Z6326,Z726,Z726⟩,⟨(R u27 Z1559 27),Z7474,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2943 121),Z4210⟩,⟨⟨Z913,Z6745,Z913,Z913⟩,⟨(R (R Z1983 u35 35) u40 40),(R (R Z7790 u35 35) u99 99),(R (R Z1983 u35 35) u40 40),(R (R Z1983 u35 35) u40 40)⟩,Z3219,(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4949,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1183,Z6981,Z1183,Z1183⟩,(R u112 (R Z2484 u108 108) 112),Z3550⟩,⟨⟨(R u91 Z555 91),Z6012,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z7333,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2776 u38 38),Z3888⟩,⟨⟨Z761,(R (R Z6457 u35 35) u99 99),Z761,Z761⟩,⟨(R Z1628 u30 30),Z7526,(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u121 Z2979 121),Z4314⟩,⟨⟨(R u91 Z973 91),Z6794,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u74 Z2162 74),Z3265,(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4797 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u116 116),(R (R Z6851 u35 35) u99 99),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u101 Z2311 101),(R u112 Z3309 112)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z5187 u120 120),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1224 u8 8),Z7035,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R Z2589 u116 116),Z3661⟩,⟨⟨Z648,(R (R Z6068 u35 35) u99 99),Z648,Z648⟩,⟨(R u94 Z1476 94),Z7390,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2850,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z6594 u35 35) u99 99),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7655 u35 35) u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z3118 57),Z4550⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4851 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1102 21),Z6920,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u112 Z2358 112),Z3378⟩,⟨⟨(R u74 Z486 74),Z5473,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7092,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u52 Z2658 52),Z3754⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R (R Z6135 u35 35) u99 99),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 Z1543 94),Z7432,(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u121 Z2930 121),Z4104⟩,⟨⟨Z883,Z6721,Z883,Z883⟩,⟨(R u37 Z1883 37),Z7756,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3192,Z4724⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4895 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u85 85),(R (R Z6950 u35 35) u99 99),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u112 Z2418 112),Z3491⟩,⟨⟨(R u74 Z508 74),(R Z5871 u120 120),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1381 91),(R (R Z7144 u35 35) u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2734 101),Z3854⟩,⟨⟨Z738,Z6340,Z738,Z738⟩,⟨(R u91 Z1584 91),Z7480,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2947 57),Z4242⟩,⟨⟨Z929,Z6767,Z929,Z929⟩,⟨(R u121 Z2102 121),Z7835,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3239,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4962 u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1195 u85 85),Z6998,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u121 Z2525 121),Z3570⟩,⟨⟨Z565,Z6022,Z565,Z565⟩,⟨(R u27 Z1400 27),Z7340,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2784,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z768,Z6472,Z768,Z768⟩,⟨(R u94 Z1634 94),(R (R Z7534 u35 35) u99 99),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4355 u120 120)⟩,⟨⟨(R u91 Z982 91),Z6803,(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z2217 u99 99) u108 108),Z3271,(R (R Z4775 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4783 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z1007 52),Z6823,(R u52 Z1007 52),(R u52 Z1007 52)⟩,(R u44 Z2227 44),Z3282⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5053 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),(R (R Z7006 u35 35) u99 99),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u52 Z2554 52),Z3614⟩,⟨⟨(R u74 Z602 74),Z6028,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1423 91),Z7361,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2802 u102 102) u120 120),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z774,Z6546,Z774,Z774⟩,⟨(R u94 Z1643 94),Z7554,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4807 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1044 21),Z6871,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z2322 101),Z3341⟩,⟨⟨Z343,Z5403,Z343,Z343⟩,⟨Z1232,Z7063,Z1232,Z1232⟩,(R u52 Z2601 52),Z3670⟩,⟨⟨Z666,Z6090,Z666,Z666⟩,⟨(R u94 Z1529 94),Z7401,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u52 Z2860 52),(R (R (R Z4034 u8 8) u72 72) u120 120)⟩,⟨⟨(R u112 Z810 112),Z6656,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7675,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z3142 121),Z4684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4868 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6930,Z1114,Z1114⟩,(R Z2380 u102 102),Z3386⟩,⟨⟨(R u74 Z495 74),Z5507,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1331 u10 10),Z7115,(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u52 (R Z2673 u36 36) 52),Z3813⟩,⟨⟨(R u94 (R u74 Z709 74) 94),Z6292,(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u94 Z1549 94),Z7450,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u121 Z2935 121),Z4158⟩,⟨⟨Z904,Z6729,Z904,Z904⟩,⟨(R u101 Z1901 101),Z7768,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u94 Z3199 94),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4902 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1160 21),Z6958,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u112 (R u104 Z2469 104) 112),Z3521⟩,⟨⟨(R u27 Z522 27),Z5960,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),(R (R Z7298 u35 35) u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2754,Z3874⟩,⟨⟨Z752,(R (R Z6368 u35 35) u99 99),Z752,Z752⟩,⟨(R u91 Z1592 91),(R (R Z7503 u35 35) u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2955 57),Z4258⟩,⟨⟨Z934,Z6776,Z934,Z934⟩,⟨(R u44 Z2118 44),Z7848,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3257,(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4788 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,(R (R Z6839 u35 35) u99 99),Z1018,Z1018⟩,Z2276,(R u112 Z3293 112)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5085,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z7024,Z1206,Z1206⟩,Z2574,Z3620⟩,⟨⟨(R Z616 u108 108),Z6044,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1427 91),(R (R Z7368 u35 35) u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2806,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z780,Z6566,Z780,Z780⟩,⟨(R u94 Z1647 94),Z7560,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R (R Z3099 u108 108) u116 116),Z4536⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4812 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6876,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2348,Z3355⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5409,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7073 u35 35) u99 99),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R (R Z2645 u99 99) u116 116),Z3743⟩,⟨⟨Z673,Z6098,Z673,Z673⟩,⟨(R u94 Z1535 94),Z7408,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u52 Z2866 52),(R (R Z4039 u8 8) u72 72)⟩,⟨⟨(R u112 Z822 112),Z6702,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u100 Z1753 100),Z7681,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z3150 121),Z4700⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4878 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1135 94),Z6936,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R Z2404 u48 48),Z3443⟩,⟨⟨(R u74 Z499 74),(R Z5853 u120 120),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u94 (R u74 Z1350 74) 94),Z7132,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨⟨(R u74 Z715 74),Z6312,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1553,(R (R Z7458 u35 35) u99 99),Z1553,Z1553⟩,(R u121 Z2940 121),Z4198⟩,⟨⟨Z909,(R (R Z6739 u35 35) u99 99),Z909,Z909⟩,⟨(R u37 Z1972 37),(R (R Z7786 u35 35) u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u94 Z3204 94),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4917 u120 120),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1180,Z6977,Z1180,Z1180⟩,(R u112 (R u104 Z2476 104) 112),Z3545⟩,⟨⟨(R u91 Z548 91),(R (R Z5994 u35 35) u99 99),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R (R Z7311 u35 35) u99 99),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2768,Z3881⟩,⟨⟨Z758,Z6384,Z758,Z758⟩,⟨Z1606,Z7510,Z1606,Z1606⟩,(R u121 Z2976 121),(R Z4298 u120 120)⟩,⟨⟨(R u91 Z967 91),(R (R Z6784 u35 35) u99 99),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u74 Z2152 74),Z3262,(R (R Z4763 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4794 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z6846,Z1029,Z1029⟩,(R u101 Z2304 101),(R u112 Z3302 112)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5099,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1214,Z7029,Z1214,Z1214⟩,Z2586,Z3637⟩,⟨⟨(R Z640 u5 5),Z6062,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1446,Z7386,Z1446,Z1446⟩,Z2829,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z800 u48 48),(R (R Z6582 u35 35) u99 99),(R Z800 u48 48),(R Z800 u48 48)⟩,⟨Z1657,Z7649,Z1657,Z1657⟩,(R (R Z3103 u108 108) u116 116),Z4544⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1098 21),Z6883,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R Z2354 u38 38),Z3373⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5428,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7085,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u52 Z2652 52),Z3749⟩,⟨⟨(R u74 Z698 74),Z6129,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u94 Z1540 94),Z7428,(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2874,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z6715,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R (R Z7739 u35 35) u99 99),(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116)⟩,Z3172,(R Z4716 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4890 u8 8) u72 72) u120 120),Z88,Z88⟩,⟨(R u94 Z1139 94),Z6945,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u112 Z2412 112),Z3471⟩,⟨⟨(R u74 Z504 74),(R Z5863 u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1378 91),(R (R Z7140 u35 35) u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨⟨Z728,Z6328,Z728,Z728⟩,⟨(R u27 Z1560 27),Z7476,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2944 121),Z4218⟩,⟨⟨Z918,Z6746,Z918,Z918⟩,⟨(R u121 Z2093 121),(R (R Z7794 u35 35) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3233,(R (R (R Z4747 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4952,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1184,(R (R Z6992 u35 35) u99 99),Z1184,Z1184⟩,(R u121 Z2516 121),Z3563⟩,⟨⟨(R u91 Z557 91),Z6018,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),(R (R Z7334 u35 35) u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2777 u38 38),Z3891⟩,⟨⟨Z763,(R (R Z6458 u35 35) u99 99),Z763,Z763⟩,⟨(R Z1629 u30 30),Z7528,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u121 Z2980 121),Z4320⟩,⟨⟨(R u91 Z977 91),Z6796,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u74 Z2163 74),Z3266,(R (R Z4768 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4798 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1038 u116 116),(R (R Z6853 u35 35) u99 99),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z2313 101),(R Z3312 u120 120)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z5299 u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1225 u8 8),Z7036,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R Z2590 u116 116),Z3663⟩,⟨⟨Z654,Z6078,Z654,Z654⟩,⟨(R u94 Z1477 94),Z7395,(R u94 Z1477 94),(R u94 Z1477 94)⟩,(R (R Z2853 u103 103) u120 120),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z804,(R (R Z6595 u35 35) u99 99),Z804,Z804⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7657 u35 35) u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z3132 121),Z4632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1105 21),Z6922,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2361,Z3380⟩,⟨⟨(R u74 Z488 74),Z5478,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7108,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u52 Z2660 52),Z3756⟩,⟨⟨(R u74 Z704 74),(R (R Z6136 u35 35) u99 99),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u94 Z1544 94),Z7433,(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u121 Z2931 121),(R Z4106 u120 120)⟩,⟨⟨Z894,(R (R Z6722 u35 35) u99 99),Z894,Z894⟩,⟨(R u37 Z1885 37),Z7757,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u94 Z3193 94),Z4726⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z6953,Z1148,Z1148⟩,(R Z2434 u103 103),Z3495⟩,⟨⟨(R u74 Z509 74),Z5872,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1382 91),Z7160,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2738 101),Z3861⟩,⟨⟨Z739,Z6346,Z739,Z739⟩,⟨(R u91 Z1585 91),Z7486,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2949 57),Z4246⟩,⟨⟨Z930,Z6769,Z930,Z930⟩,⟨(R u121 Z2106 121),Z7840,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3245,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4963,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1196 u85 85),Z6999,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u121 Z2529 121),Z3572⟩,⟨⟨(R u44 Z583 44),Z6024,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1401 27),Z7342,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2786,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z770,Z6489,Z770,Z770⟩,⟨(R u94 Z1635 94),(R (R Z7536 u35 35) u99 99),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4356 u120 120)⟩,⟨⟨Z989,Z6804,Z989,Z989⟩,(R Z2219 u108 108),Z3273,(R (R Z4776 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4784 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z1008 52),Z6824,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u44 Z2233 44),(R Z3285 u48 48)⟩,⟨⟨Z247,Z5073,Z247,Z247⟩,⟨Z1201,(R (R Z7007 u35 35) u99 99),Z1201,Z1201⟩,(R u52 Z2557 52),Z3615⟩,⟨⟨(R u74 Z603 74),Z6038,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1424 91),(R (R Z7364 u35 35) u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2803 u102 102) u120 120),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z775,Z6550,Z775,Z775⟩,⟨(R u94 Z1644 94),Z7555,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u52 (R u44 Z3066 44) 52),Z4470⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6872,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2325,Z3351⟩,⟨⟨(R Z347 u72 72),(R Z5404 u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1249 u120 120),Z7068,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R (R Z2641 u99 99) u116 116),Z3680⟩,⟨⟨Z669,Z6092,Z669,Z669⟩,⟨(R u94 Z1530 94),(R (R Z7402 u35 35) u99 99),(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2861,(R (R (R Z4035 u8 8) u72 72) u120 120)⟩,⟨⟨(R u112 Z813 112),Z6662,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7676,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z3143 121),Z4688⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4870 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1132 94),Z6931,(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z2382,Z3388⟩,⟨⟨(R u74 Z496 74),(R Z5747 u120 120),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u94 Z1344 94),Z7116,(R u94 Z1344 94),(R u94 Z1344 94)⟩,Z2700,Z3814⟩,⟨⟨(R u94 Z711 94),Z6309,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1550 94),Z7452,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u121 Z2936 121),Z4178⟩,⟨⟨Z906,Z6730,Z906,Z906⟩,⟨(R u101 Z1902 101),(R (R Z7782 u35 35) u99 99),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3201,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4903 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u21 Z1162 21),Z6972,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u112 (R u104 Z2470 104) 112),Z3524⟩,⟨⟨(R u91 Z541 91),Z5976,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z7304,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2755,Z3875⟩,⟨⟨Z753,Z6378,Z753,Z753⟩,⟨(R u91 Z1596 91),Z7506,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2973 121),Z4264⟩,⟨⟨Z935,Z6777,Z935,Z935⟩,(R u44 Z2128 44),Z3258,(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4790 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1021,Z6842,Z1021,Z1021⟩,(R u37 Z2278 37),Z3294⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5088,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1208,Z7025,Z1208,Z1208⟩,Z2577,Z3632⟩,⟨⟨Z621,Z6046,Z621,Z621⟩,⟨(R u91 Z1428 91),(R (R Z7369 u35 35) u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2811,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z783,Z6568,Z783,Z783⟩,⟨(R u94 Z1648 94),Z7566,(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R Z3100 u116 116),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4815 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6877,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R (R Z2350 u38 38) u48 48),Z3357⟩,⟨⟨(R Z352 u103 103),(R Z5412 u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7076,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u52 Z2648 52),Z3745⟩,⟨⟨Z675,Z6100,Z675,Z675⟩,⟨(R u94 Z1537 94),Z7410,(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2868,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z6704,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u100 Z1754 100),(R (R Z7735 u35 35) u99 99),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z3155,Z4708⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u94 Z1136 94),(R (R Z6937 u35 35) u99 99),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R Z2405 u48 48),Z3449⟩,⟨⟨(R u74 Z500 74),Z5854,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u94 Z1351 94),Z7134,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u37 Z2712 37),Z3822⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R (R Z6314 u35 35) u99 99),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1554 27),(R (R Z7459 u35 35) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2941 121),Z4202⟩,⟨⟨Z910,Z6742,Z910,Z910⟩,⟨(R u37 Z1973 37),(R (R Z7788 u35 35) u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3205,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4947,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1181,Z6979,Z1181,Z1181⟩,(R u112 Z2477 112),Z3546⟩,⟨⟨(R u91 Z550 91),(R (R Z5996 u35 35) u99 99),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z7317,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2771,Z3883⟩,⟨⟨Z759,Z6390,Z759,Z759⟩,⟨Z1623,(R (R Z7522 u35 35) u99 99),Z1623,Z1623⟩,(R u121 Z2977 121),(R Z4299 u120 120)⟩,⟨⟨(R u91 Z970 91),Z6787,(R u91 Z970 91),(R u91 Z970 91)⟩,Z2160,Z3263,(R (R (R Z4764 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z6847,Z1032,Z1032⟩,(R u101 Z2307 101),Z3303⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5179 u120 120),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1216,Z7030,Z1216,Z1216⟩,Z2587,Z3639⟩,⟨⟨(R Z642 u5 5),Z6064,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1447,Z7387,Z1447,Z1447⟩,Z2830,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R Z6592 u35 35) u99 99),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7651,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z3106 57),Z4546⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4846 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1099 21),Z6889,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R (R Z2355 u38 38) u48 48),Z3375⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5456,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7086 u35 35) u99 99),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u52 Z2654 52),Z3750⟩,⟨⟨(R u94 Z700 94),(R (R Z6133 u35 35) u99 99),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1541 94),Z7429,(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u52 Z2877 52),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z6717,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1879 37),(R (R Z7740 u35 35) u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3175,(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4891 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z6947,Z1140,Z1140⟩,(R u112 Z2414 112),Z3472⟩,⟨⟨(R u74 Z506 74),(R Z5869 u120 120),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1379 91),(R (R Z7142 u35 35) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2729 101),Z3833⟩,⟨⟨Z733,Z6330,Z733,Z733⟩,⟨(R u27 Z1564 27),Z7477,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2945 121),Z4230⟩,⟨⟨Z922,Z6747,Z922,Z922⟩,⟨(R u121 Z2096 121),(R (R Z7795 u35 35) u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3234,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4957,Z175,Z175⟩,⟨Z1193,Z6995,Z1193,Z1193⟩,(R u121 Z2519 121),Z3564⟩,⟨⟨(R u91 Z558 91),Z6019,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z7337,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2778 u38 38),Z3915⟩,⟨⟨Z764,(R (R Z6459 u35 35) u99 99),Z764,Z764⟩,⟨(R Z1630 u30 30),Z7530,(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u121 Z2981 121),Z4348⟩,⟨⟨(R u91 Z979 91),(R (R Z6797 u35 35) u99 99),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2164 u108 108),Z3268,(R (R Z4770 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4799 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1039 u116 116),(R (R Z6854 u35 35) u99 99),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u101 Z2316 101),Z3322⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5307 u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1227 u8 8),Z7056,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R Z2591 u116 116),Z3665⟩,⟨⟨Z657,Z6080,Z657,Z657⟩,⟨(R u94 Z1483 94),Z7396,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z806,(R (R Z6596 u35 35) u99 99),Z806,Z806⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7658 u35 35) u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z3136 121),(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4856 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,(R (R Z6923 u35 35) u99 99),Z1107,Z1107⟩,(R u112 Z2367 112),Z3382⟩,⟨⟨(R u74 Z489 74),(R Z5484 u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7109 u35 35) u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u52 Z2662 52),Z3799⟩,⟨⟨(R u94 Z705 94),Z6238,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1546 94),(R (R Z7444 u35 35) u99 99),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u121 Z2932 121),(R Z4108 u120 120)⟩,⟨⟨Z896,Z6725,Z896,Z896⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7758,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u94 Z3194 94),Z4727⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1151 21),Z6954,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u112 (R u104 Z2463 104) 112),Z3496⟩,⟨⟨(R u74 Z510 74),Z5954,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1383 91),Z7171,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2740 101),Z3866⟩,⟨⟨Z742,Z6348,Z742,Z742⟩,⟨(R u91 Z1586 91),Z7487,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2951 57),Z4250⟩,⟨⟨Z931,(R (R Z6770 u35 35) u99 99),Z931,Z931⟩,⟨(R u121 Z2109 121),Z7841,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3246,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5047 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1197 u85 85),Z7000,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u121 Z2532 121),Z3574⟩,⟨⟨(R u74 Z592 74),Z6025,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1404 27),(R (R Z7353 u35 35) u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2788,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z771,Z6491,Z771,Z771⟩,⟨(R u94 Z1636 94),(R (R Z7537 u35 35) u99 99),(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R u121 (R u91 Z3029 91) 121),Z4364⟩,⟨⟨Z1001,Z6805,Z1001,Z1001⟩,(R (R Z2220 u99 99) u108 108),Z3275,(R (R (R Z4780 u8 8) u72 72) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24965 ok24965)
