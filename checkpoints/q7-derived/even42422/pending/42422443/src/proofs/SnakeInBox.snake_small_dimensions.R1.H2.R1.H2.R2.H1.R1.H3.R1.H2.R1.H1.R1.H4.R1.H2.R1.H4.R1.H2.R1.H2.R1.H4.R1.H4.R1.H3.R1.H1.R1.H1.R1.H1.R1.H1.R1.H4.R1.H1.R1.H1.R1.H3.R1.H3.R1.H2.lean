import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s26646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959404) (lf 57349) (lf 57349)) (node (lf 11879653543) (lf 2023504) (lf 11879653543) (lf 11879653543)) (node (lf 117112149942421) (lf 8781650062872800903194) (lf 117112149942421) (lf 117112149942421)) (lf 2023655)) (node (node (lf 1269899) (lf 16107700288) (lf 1269899) (lf 1269899)) (node (lf 131954281685166) (lf 8191147077034557440008) (lf 131954281685166) (lf 131954281685166)) (node (lf 1826911) (lf 8781541999571487998020) (lf 1826911) (lf 1826911)) (lf 70927023841401)) (node (node (lf 88520954929301) (lf 139654083887148) (lf 88520954929301) (lf 88520954929301)) (node (lf 16980123835) (lf 107761669537806) (lf 16980123835) (lf 16980123835)) (node (lf 16443613381) (lf 127558113624156) (lf 16443613381) (lf 16443613381)) (lf 3375401)) (node (node (lf 88521357582479) (lf 882786898811584532) (lf 88521357582479) (lf 88521357582479)) (node (lf 1459212463387459588) (lf 891794095449096212) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132507192090799) (lf 3342703))) (node (node (node (lf 1204359) (lf 1144037459983581280) (lf 1204359) (lf 1204359)) (node (lf 3959808045) (lf 15973376110) (lf 3959808045) (lf 3959808045)) (node (lf 122609976631447) (lf 9445624766435030515744) (lf 122609976631447) (lf 122609976631447)) (lf 16980599003)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 990866690986868744) (lf 12416622741) (lf 12416622741)) (node (lf 140202833862815) (lf 8560280149878373056580) (lf 140202833862815) (lf 140202833862815)) (lf 141304224686305)) (node (node (lf 50029859659795) (lf 131956429357152) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362592287) (lf 1071934784022380558) (lf 4362592287) (lf 4362592287)) (node (lf 9076870068535266394278) (lf 8781713150650979549278) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 999897533902471194) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 963880284776317062) (lf 140747421515796) (lf 963880284776317062) (lf 963880284776317062)) (lf 141303419347177) (lf 3359103))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 8781289765007005958152) (lf 61026184060943) (lf 61026184060943)) (node (lf 16846151899) (lf 9445723845626832846880) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 83418980840614172431630340) (lf 1080980469271134236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2023615) (lf 8781650052977196253192) (lf 2023615) (lf 2023615)) (node (lf 70925010329633) (lf 1153030364848586822) (lf 70925010329633) (lf 70925010329633)) (lf 3383707)) (node (node (lf 51129505521691) (lf 1144052859924365436) (lf 51129505521691) (lf 51129505521691)) (node (lf 1581121) (lf 7305604288900155785236) (lf 1581121) (lf 1581121)) (lf 9150666052579047833768) (lf 3195211)) (node (node (lf 106113677910169) (lf 891820490371940420) (lf 106113677910169) (lf 106113677910169)) (node (lf 1794253) (lf 8781370839695903424538) (lf 1794253) (lf 1794253)) (lf 2056439) (lf 12886040640))) (node (node (node (lf 13355901063) (lf 12885426220) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 84671522357256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839366271999406669852) (lf 1071953475720052784) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 115457138711704186634747966)) (node (node (lf 5838675991) (lf 1080987067146305576) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 8117261024846317568014) (lf 12953526441) (lf 12953526441)) (node (lf 1859747) (lf 15570108496) (lf 1859747) (lf 1859747)) (lf 3391763)) (node (node (lf 121506840682645) (lf 1062947927477813256) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559265) (lf 792714903646765076) (lf 17248559265) (lf 17248559265)) (lf 1639378441399517228) (lf 3342685)) (node (node (lf 1482921) (lf 1153057307447263300) (lf 1482921) (lf 1482921)) (node (lf 22549364817) (lf 891797393983979546) (lf 22549364817) (lf 22549364817)) (lf 16980582645) (lf 810734803673841694)))) (node (node (node (node (lf 155655) (lf 864793392365174842) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 135804584968272) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470204565) (lf 96767761055776) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466164280)) (node (node (lf 17985536028) (lf 14228717652) (lf 17985536028) (lf 17985536028)) (node (lf 483379) (lf 107761266884616) (lf 483379) (lf 483379)) (node (lf 69825498701911) (lf 999906875724660804) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808577)) (node (node (lf 101715631349909) (lf 1080987067951611956) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953493661) (lf 8707745986390446866446) (lf 12953493661) (lf 12953493661)) (node (lf 1099008067021586628) (lf 129757271130206) (lf 1099008067021586628) (lf 1099008067021586628)) (lf 3326251)) (node (node (lf 122608365609119) (lf 135799618797588) (lf 122608365609119) (lf 122608365609119)) (node (lf 13758963909) (lf 9932767252) (lf 13758963909) (lf 13758963909)) (lf 131407411994799) (lf 3473779))) (node (node (node (lf 1597579) (lf 1144052853146370172) (lf 1597579) (lf 1597579)) (node (lf 1342130966160048162) (lf 1153042462899437660) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1108003719927611542) (lf 1044923081460154400) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114816699)) (node (node (lf 10403094675) (lf 16913399932) (lf 10403094675) (lf 10403094675)) (node (lf 16443154581) (lf 1071931485487497224) (lf 16443154581) (lf 16443154581)) (node (lf 140202699579551) (lf 8707863109667572662340) (lf 140202699579551) (lf 140202699579551)) (lf 141303956250817)) (node (node (lf 87421711769747) (lf 139654084493438) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 127552879132686) (lf 4228243487) (lf 4228243487)) (lf 1908841) (lf 3547567)) (node (node (lf 53328528793629) (lf 1153019921233346586) (lf 53328528793629) (lf 53328528793629)) (node (lf 128106595147973) (lf 8781641052375011262484) (lf 128106595147973) (lf 128106595147973)) (lf 1153054011731837160) (lf 3506559))) (node (node (node (lf 1105927) (lf 13423067166) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 7231790284410349322248) (lf 7449468943) (lf 7449468943)) (node (lf 9224371956933029675162) (lf 107763951239216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719085)) (node (node (lf 117108525670547) (lf 9298167905236374257692) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361316282518) (lf 5903624714399380570126) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010214945) (lf 130855172161606) (lf 70925010214945) (lf 70925010214945)) (lf 3326217)) (node (node (lf 2214830101) (lf 1112470480947937288) (lf 2214830101) (lf 2214830101)) (node (lf 11806492703664302850080) (lf 8707556838504631844884) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 893035) (lf 3342667)) (node (node (lf 123708011454621) (lf 13154803780) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925315) (lf 96767358402586) (lf 1925315) (lf 1925315)) (lf 2056403) (lf 15033524320))) (node (node (node (lf 1188972292462395396) (lf 16643981356) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416622125) (lf 8781343808202534502408) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510733455517) (lf 130853695766576) (lf 121510733455517) (lf 121510733455517)) (lf 141304358887647)) (node (node (lf 10268893319) (lf 1035923578652311596) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 720654011073822734) (lf 16711622825) (lf 16711622825)) (node (lf 15906709731) (lf 999920069864292432) (lf 15906709731) (lf 15906709731)) (lf 3408153)) (node (node (lf 1302559) (lf 1153019920025387016) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 8560081965106489327636) (lf 141300197630113) (lf 141300197630113)) (lf 16980484331) (lf 3342687)) (node (node (lf 3154452519) (lf 16577511494) (lf 3154452519) (lf 3154452519)) (node (lf 14430150867) (lf 990876586591518746) (lf 14430150867) (lf 14430150867)) (lf 2072821) (lf 131951999672350)))) (node (node (node (node (lf 548883) (lf 131954281373760) (lf 548883) (lf 548883)) (node (lf 12416524425) (lf 135805524607056) (lf 12416524425) (lf 12416524425)) (node (lf 1098995421161226388) (lf 107762877497376) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410315284664)) (node (node (lf 148437156880390) (lf 16644636792) (lf 148437156880390) (lf 148437156880390)) (node (lf 1532083) (lf 8707745983091911983112) (lf 1532083) (lf 1532083)) (node (lf 52232909938719) (lf 1153029265336959044) (lf 52232909938719) (lf 52232909938719)) (lf 70926889394241)) (node (node (lf 828750302635278484) (lf 9298167925027583557696) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105565599989916) (lf 8117459183229922230286) (lf 105565599989916) (lf 105565599989916)) (node (lf 108203214755541699262988326) (lf 140753058660456) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424565)) (node (node (lf 122606218076303) (lf 1112485875318915098) (lf 122606218076303) (lf 122606218076303)) (node (lf 7822338331541218279556) (lf 1062930883168305172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1144046262788374702) (lf 3408249))) (node (node (node (lf 73733) (lf 123155503644696) (lf 73733) (lf 73733)) (node (lf 401453) (lf 5460875831733246869512) (lf 401453) (lf 401453)) (node (lf 8255152219) (lf 122056528871456) (lf 8255152219) (lf 8255152219)) (lf 2072701)) (node (node (lf 14161240211) (lf 139654889193596) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 130851011411976) (lf 1515687) (lf 1515687)) (node (lf 1144037465621446814) (lf 9445777908613570691140) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9482770506747171569856)) (node (node (lf 6862900449933387776138) (lf 1117024664016584800) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575583) (lf 8560280120191559106574) (lf 12953575583) (lf 12953575583)) (lf 15638257833) (lf 3260741)) (node (node (lf 53328528777241) (lf 12013797408) (lf 53328528777241) (lf 53328528777241)) (node (lf 127556839325892) (lf 8707908119275567382548) (lf 127556839325892) (lf 127556839325892)) (lf 1153054011597586608) (lf 10604339230))) (node (node (node (lf 4764852231) (lf 138549069316126) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 8191020976244990836744) (lf 131404458762415) (lf 131404458762415)) (node (lf 68725718605909) (lf 891809488611885104) (lf 68725718605909) (lf 68725718605909)) (lf 17249050845)) (node (node (lf 117110136316053) (lf 1144046257217454108) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 81373390077966) (lf 8120639541) (lf 8120639541)) (node (lf 141302345474209) (lf 9445723866517553774662) (lf 141302345474209) (lf 141302345474209)) (lf 3260685)) (node (node (lf 10478164982626875818004) (lf 891811141637423112) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691323553) (lf 720657309608706068) (lf 106115691323553) (lf 106115691323553)) (lf 15906726115) (lf 3260753)) (node (node (lf 1008911880453079196) (lf 999906881429028932) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1053962173263921290) (lf 7305793443383040573466) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 1728691) (lf 1966275))) (node (node (node (lf 110512261243017) (lf 13423247412) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381430828) (lf 87970057289736) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 139103322218653) (lf 8707854091473201627184) (lf 139103322218653) (lf 139103322218653)) (lf 140204578824383)) (node (node (lf 10671546503) (lf 1116998268757737516) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957909018) (lf 7231916388498450808846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1941731) (lf 1153042459476590672) (lf 1941731) (lf 1941731)) (lf 3326235)) (node (node (lf 52228882915343) (lf 990890333842407438) (lf 52228882915343) (lf 52228882915343)) (node (lf 680003) (lf 882786896194338836) (lf 680003) (lf 680003)) (lf 16980484301) (lf 3195245)) (node (node (lf 15503515811) (lf 1062958375723958342) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 1071941381092147226) (lf 14430134419) (lf 14430134419)) (lf 2007221) (lf 92368305225768)))) (node (node (node (node (lf 1138821) (lf 131956428857440) (lf 1138821) (lf 1138821)) (node (lf 128104984289417) (lf 15838576691) (lf 128104984289417) (lf 128104984289417)) (node (lf 12618104422856248672278) (lf 8707745996286051516448) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389615675)) (node (node (lf 86871016292486) (lf 138552693194836) (lf 86871016292486) (lf 86871016292486)) (node (lf 1387139475112869908) (lf 8117459179931387346952) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12913288357932669026334) (lf 129755526299716) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 141304358904001)) (node (node (lf 1269787) (lf 1144046259633373248) (lf 1269787) (lf 1269787)) (node (lf 138550948823196) (lf 990869989521752078) (lf 138550948823196) (lf 138550948823196)) (node (lf 128108608413863) (lf 9445732885811436437596) (lf 128108608413863) (lf 128108608413863)) (lf 3391803)) (node (node (lf 8191075032088930599054) (lf 98416626106394) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468229558381068294) (lf 122055723565076) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 132507192107185) (lf 3219847))) (node (node (node (lf 565253) (lf 116558702215196) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 78074452492296) (lf 1433647) (lf 1433647)) (node (lf 14832853203) (lf 140748226822176) (lf 14832853203) (lf 14832853203)) (lf 14020102025499227619436)) (node (node (lf 46731190542357) (lf 783712100156801052) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466535) (lf 8707854069482969071624) (lf 1466535) (lf 1466535)) (node (lf 70925010329693) (lf 999907975236288582) (lf 70925010329693) (lf 70925010329693)) (lf 3162371)) (node (node (lf 8043618172539877081226) (lf 9372063005305799114848) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325179) (lf 9445795893325266255886) (lf 17114325179) (lf 17114325179)) (lf 16175145161) (lf 3227975)) (node (node (lf 10625756967207516225564) (lf 1112497971423395888) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127556839309448) (lf 87971265249306) (lf 127556839309448) (lf 127556839309448)) (lf 2056437) (lf 548908))) (node (node (node (lf 13355786375) (lf 136350717116456) (lf 13355786375) (lf 13355786375)) (node (lf 855780697969049742) (lf 5903651732698609958920) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 53332555767837) (lf 990888681219424304) (lf 53332555767837) (lf 53332555767837)) (lf 16980484317)) (node (node (lf 7822230218758660702340) (lf 8265006128515753967656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825541145) (lf 7231817309306648477710) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668512) (lf 9445777909713082318918) (lf 140752589668512) (lf 140752589668512)) (lf 3211535)) (node (node (lf 10537361557) (lf 12013600776) (lf 10537361557) (lf 10537361557)) (node (lf 12953526433) (lf 8560009907512451268628) (lf 12953526433) (lf 12953526433)) (lf 1126030764565946594) (lf 3359063)) (node (node (lf 1368227) (lf 1071964475467087940) (lf 1368227) (lf 1368227)) (node (lf 129757137707204) (lf 8191237158922709663770) (lf 129757137707204) (lf 129757137707204)) (lf 8121131061) (lf 756690508633669660))) (node (node (node (lf 7379454317793297612932) (lf 136351925076026) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607913) (lf 9445453616455050592264) (lf 132504104607913) (lf 132504104607913)) (node (lf 9298167940976811344028) (lf 108864805060676) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 136352864600108) (lf 1253401) (lf 1253401)) (node (lf 138001528610971) (lf 8117360104038119899150) (lf 138001528610971) (lf 138001528610971)) (node (lf 1941737) (lf 1062977062656868432) (lf 1941737) (lf 1941737)) (lf 3178785)) (node (node (lf 88521357615255) (lf 1153057303823384590) (lf 88521357615255) (lf 88521357615255)) (node (lf 1728707) (lf 8560172037099036901396) (lf 1728707) (lf 1728707)) (lf 1648378493627318318) (lf 3211631)) (node (node (lf 8486285992611741450374) (lf 1153057307581481030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 130852219371546) (lf 51132995510293) (lf 51132995510293)) (lf 974951) (lf 95666840125484))))) (node (node (node (node (node (lf 155653) (lf 864786795295408174) (lf 155653) (lf 155653)) (node (lf 11342766217) (lf 120958292295760) (lf 11342766217) (lf 11342766217)) (node (lf 134705007206597) (lf 9445732849527552720922) (lf 134705007206597) (lf 134705007206597)) (lf 2023639)) (node (node (lf 3020136453) (lf 136352327729216) (lf 3020136453) (lf 3020136453)) (node (lf 1080969475564880040) (lf 8707655911099364409352) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332690034775) (lf 9445624786226239815748) (lf 53332690034775) (lf 53332690034775)) (lf 70927023841377)) (node (node (lf 84122774184073) (lf 1135043453861691436) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840477) (lf 8117450176030667472910) (lf 12550840477) (lf 12550840477)) (node (lf 2007277) (lf 129757136912476) (lf 2007277) (lf 2007277)) (lf 3162411)) (node (node (lf 122606352326807) (lf 1112496870032703508) (lf 122606352326807) (lf 122606352326807)) (node (lf 178125514752004) (lf 108861583835156) (lf 178125514752004) (lf 178125514752004)) (lf 140203907735783) (lf 3482023))) (node (node (node (lf 1335431) (lf 136355549110392) (lf 1335431) (lf 1335431)) (node (lf 7181033517) (lf 16577839214) (lf 7181033517) (lf 7181033517)) (node (lf 118211661586583) (lf 10738073632) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 999873890375827464) (lf 12416622741) (lf 12416622741)) (node (lf 140202699612375) (lf 8707854102468317904964) (lf 140202699612375) (lf 140202699612375)) (lf 141304224686273)) (node (node (lf 10404368998033204142098) (lf 131956832010342) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523358271) (lf 1152999578523009038) (lf 8523358271) (lf 8523358271)) (node (lf 9076843046387410583718) (lf 9445795942803289505896) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408193)) (node (node (lf 1318945) (lf 1112511164086730778) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 8191345242015231868948) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507057856689) (lf 3383707))) (node (node (node (lf 1220741) (lf 139648446742556) (lf 1220741) (lf 1220741)) (node (lf 3154436111) (lf 5682263782215928414216) (lf 3154436111) (lf 3154436111)) (node (lf 14967070875) (lf 9445732852826087604256) (lf 14967070875) (lf 14967070875)) (lf 17249050875)) (node (node (lf 83418980840616371656237060) (lf 8265105201110486532124) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1368215) (lf 8707908112678497615880) (lf 1368215) (lf 1368215)) (node (lf 70925010313297) (lf 120959567364166) (lf 70925010313297) (lf 70925010313297)) (lf 3178761)) (node (node (lf 1946378261) (lf 806222407751811080) (lf 1946378261) (lf 1946378261)) (node (lf 70922862469153) (lf 693635711844433940) (lf 70922862469153) (lf 70922862469153)) (lf 1925227) (lf 3244363)) (node (node (lf 123705863954585) (lf 1112497972765573188) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925325) (lf 7231916395095520575514) (lf 1925325) (lf 1925325)) (lf 2023635) (lf 1638539))) (node (node (node (lf 13356032135) (lf 1638444) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 8117261021547782684680) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861148) (lf 120958090969136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 115457138711704186634616894)) (node (node (lf 5838725143) (lf 9298167911833444024360) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 8707556835206096961550) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 15838576720) (lf 15772475619) (lf 15772475619)) (lf 3227925)) (node (node (lf 14832378013) (lf 1112518859460280328) (lf 14832378013) (lf 14832378013)) (node (lf 106115288670369) (lf 96766955749396) (lf 106115288670369) (lf 106115288670369)) (lf 1639378441399517228) (lf 3162463)) (node (node (lf 1384581) (lf 108863664291910) (lf 1384581) (lf 1384581)) (node (lf 22549364817) (lf 108861986488346) (lf 22549364817) (lf 22549364817)) (lf 2040053) (lf 837756401438113822)))) (node (node (node (node (lf 286727) (lf 1116994971498381370) (lf 286727) (lf 286727)) (node (lf 12416589993) (lf 127555362160720) (lf 12416589993) (lf 12416589993)) (node (lf 1098999269653364932) (lf 8117360113933724549152) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141303956185273)) (node (node (lf 147337511141380) (lf 15034024032) (lf 147337511141380) (lf 147337511141380)) (node (lf 417827) (lf 8117450172732132589576) (lf 417827) (lf 417827)) (node (lf 53332690001951) (lf 1044942872669454404) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 101715094446217) (lf 131954818678848) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123829) (lf 8781532962685419290638) (lf 16980123829) (lf 16980123829)) (node (lf 1892455) (lf 130856782774366) (lf 1892455) (lf 1892455)) (lf 3211569)) (node (node (lf 87421577519247) (lf 12013699092) (lf 87421577519247) (lf 87421577519247)) (node (lf 112713432342661) (lf 990873288056635412) (lf 112713432342661) (lf 112713432342661)) (lf 140203773452463) (lf 3539315))) (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (node (lf 1342130966965370924) (lf 1112518865231642718) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1108007568553853078) (lf 1062937480238071840) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846250171)) (node (node (lf 14161191059) (lf 17047617662) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123072213014) (lf 120955406614536) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144037465621479638) (lf 8781650085962545086532) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141303419248833)) (node (node (lf 102815008792731) (lf 1080987070099095636) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 129751902421006) (lf 8523341855) (lf 8523341855)) (lf 66527500754985) (lf 3178821)) (node (node (lf 35736342749209) (lf 1112485875721568288) (lf 35736342749209) (lf 35736342749209)) (node (lf 110514274869385) (lf 9445723839029763080212) (lf 110514274869385) (lf 110514274869385)) (lf 1085498367919587504) (lf 3539327))) (node (node (node (lf 1006706695) (lf 117658348077086) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 666607517010395144) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810525) (lf 8117450194722365145136) (lf 1810525) (lf 1810525)) (lf 17249050869)) (node (node (lf 99516339658901) (lf 9371954881531346681884) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 6493920524759159963662) (lf 1515577) (lf 1515577)) (node (lf 141302345490653) (lf 140750776959046) (lf 141302345490653) (lf 141302345490653)) (lf 3178765)) (node (node (lf 51129505521685) (lf 1112477078017802248) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575601) (lf 8781343814799604269076) (lf 12953575601) (lf 12953575601)) (lf 909419) (lf 3178833)) (node (node (lf 123708011454617) (lf 16577495108) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925339) (lf 8117360110635189665818) (lf 1925339) (lf 1925339)) (lf 2056371) (lf 15033172035))) (node (node (node (lf 110511187370119) (lf 16912449580) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622121) (lf 9445426594857286320136) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709890928845) (lf 140749300564016) (lf 123709890928845) (lf 123709890928845)) (lf 141304358887615)) (node (node (lf 14429659287) (lf 1144009971319816236) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 87970459942926) (lf 16711622809) (lf 16711622809)) (node (lf 15638225093) (lf 1044956066809086032) (lf 15638225093) (lf 15638225093)) (lf 3162395)) (node (node (lf 18144022454287) (lf 882803942785318926) (lf 18144022454287) (lf 18144022454287)) (node (lf 9445602264933327044768) (lf 8707655917696434176020) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16980517101) (lf 3514795)) (node (node (lf 11745435815) (lf 1112510067527876678) (lf 11745435815) (lf 11745435815)) (node (lf 14698586323) (lf 999883785980477466) (lf 14698586323) (lf 14698586323)) (lf 16980549845) (lf 1116979578335592478)))) (node (node (node (node (lf 548899) (lf 1116998270033264704) (lf 548899) (lf 548899)) (node (lf 15637749897) (lf 135805658841168) (lf 15637749897) (lf 15637749897)) (node (lf 9003002017000365523092) (lf 8117450185926272122912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521933496)) (node (node (lf 148437157003279) (lf 16913072252) (lf 148437157003279) (lf 148437157003279)) (node (lf 1466531) (lf 8781532959386884407304) (lf 1466531) (lf 1466531)) (node (lf 69825364418591) (lf 120959433146436) (lf 69825364418591) (lf 69825364418591)) (lf 70926620958785)) (node (node (lf 828746454143238280) (lf 9371954901322555981888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138551351525556) (lf 8191246159524894654478) (lf 138551351525556) (lf 138551351525556)) (node (lf 128108608643271) (lf 130857722298476) (lf 128108608643271) (lf 128108608643271)) (lf 3522869)) (node (node (lf 122606218043535) (lf 882803943590625306) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 1071938082557263892) (lf 1630279) (lf 1630279)) (lf 1144046262788341934) (lf 3424633))) (node (node (node (lf 1409359877) (lf 16107372568) (lf 1409359877) (lf 1409359877)) (node (lf 7315267629) (lf 5682236760618164142088) (lf 7315267629) (lf 7315267629)) (node (lf 6241869851) (lf 127554087092256) (lf 6241869851) (lf 6241869851)) (lf 68727732019293)) (node (node (lf 7748434236364146507923) (lf 131954818351128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515671) (lf 140746616209416) (lf 1515671) (lf 1515671)) (node (lf 1144036915530088606) (lf 8781713136357328388164) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9482770506746634698944)) (node (node (lf 8043492070650799079562) (lf 1135039062526099552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114341567) (lf 8707854072781503954958) (lf 17114341567) (lf 17114341567)) (lf 136904835915977) (lf 3342661)) (node (node (lf 53330676293661) (lf 1062947929088426016) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514207752328) (lf 8781713109969049321492) (lf 110514207752328) (lf 110514207752328)) (lf 1007733) (lf 13087522846))) (node (node (node (lf 9597689991) (lf 139648580960286) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 8559955857719852957704) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133398294557) (lf 108863462883376) (lf 51133398294557) (lf 51133398294557)) (lf 139104664527069)) (node (node (lf 6641530511650192507012) (lf 9372062967922403770396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543145) (lf 8117234003248553295886) (lf 4362543145) (lf 4362543145)) (node (lf 140752589668572) (lf 8707863110767084290118) (lf 140752589668572) (lf 140752589668572)) (lf 3293453)) (node (node (lf 88521223397525) (lf 1112497968739041288) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744817) (lf 87970862596116) (lf 141300197744817) (lf 141300197744817)) (lf 16846266603) (lf 3293521)) (node (node (lf 1008911880453079192) (lf 1112511166905303108) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14832738501) (lf 882790194729222170) (lf 14832738501) (lf 14832738501)) (lf 9224480056518695862450) (lf 16644137080))) (node (node (node (lf 756688309476966532) (lf 16107601972) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474381414440) (lf 8117288043145546956808) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 139103053717661) (lf 8707863098672456384560) (lf 139103053717661) (lf 139103053717661)) (lf 140203773386943)) (node (node (lf 14429708439) (lf 1135012667535654956) (lf 14429708439) (lf 14429708439)) (node (lf 12819325083) (lf 7305703364793423233038) (lf 12819325083) (lf 12819325083)) (node (lf 1859781) (lf 1044957166320730192) (lf 1859781) (lf 1859781)) (lf 3490077)) (node (node (lf 52231030431759) (lf 999897533097164814) (lf 52231030431759) (lf 52231030431759)) (node (lf 811075) (lf 107762072190996) (lf 811075) (lf 811075)) (lf 1135039063399416012) (lf 3244397)) (node (node (lf 11745419399) (lf 1112518863621029958) (lf 11745419399) (lf 11745419399)) (node (lf 14698569875) (lf 120956614574106) (lf 14698569875) (lf 14698569875)) (lf 16443416757) (lf 783718703467708456)))) (node (node (node (node (lf 1204357) (lf 131956428505155) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 15839158380) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104419007622332438) (lf 8781532972581023940640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523833403)) (node (node (lf 95667109314694) (lf 123159664394326) (lf 95667109314694) (lf 95667109314694)) (node (lf 1387172460663054386) (lf 8191246156226359771144) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 12913288357932668993566) (lf 130855037943876) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 141304224751857)) (node (node (lf 32437673631771) (lf 9298276011418640646208) (lf 32437673631771) (lf 32437673631771)) (node (lf 138551351476380) (lf 999877188910710798) (lf 138551351476380) (lf 138551351476380)) (node (lf 131407143526599) (lf 8707908158857985982556) (lf 131407143526599) (lf 131407143526599)) (lf 3506491)) (node (node (lf 8191210140627843104918) (lf 135800021450778) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023060679) (lf 127553281785876) (lf 127008023060679) (lf 127008023060679)) (lf 141303419363561) (lf 3391869))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 8117206978352254140424) (lf 4228259887) (lf 4228259887)) (node (lf 16846135515) (lf 8191345248612301635616) (lf 16846135515) (lf 16846135515)) (lf 14020102025499227619420)) (node (node (lf 46732801155093) (lf 1008916278163537948) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466519) (lf 8781641045777941495816) (lf 1466519) (lf 1466519)) (node (lf 53332690051105) (lf 1044943972181082182) (lf 53332690051105) (lf 53332690051105)) (lf 3252619)) (node (node (lf 1286173) (lf 9372081019704308629600) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 5903651739295679725588) (lf 12819226783) (lf 12819226783)) (lf 16712016073) (lf 3293511)) (node (node (lf 10625756967207516225560) (lf 135801497845808) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 876635) (lf 8117288053041151606810) (lf 876635) (lf 876635)) (lf 2007267) (lf 11678081070))) (node (node (node (lf 10134610055) (lf 138549740404776) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410598) (lf 7231817306008113594376) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725987057693) (lf 999895880608383024) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131228)) (node (node (lf 7822230220957683957892) (lf 9150449844055423057960) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 7305604285601620901902) (lf 12953526453) (lf 12953526453)) (node (lf 140752589652128) (lf 8781713137456840015942) (lf 140752589652128) (lf 140752589652128)) (lf 3244303)) (node (node (lf 121506572230805) (lf 990890333439754248) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559289) (lf 8707583860102396117012) (lf 17248559289) (lf 17248559289)) (lf 1941613) (lf 3490135)) (node (node (lf 1859747) (lf 1071964471440556100) (lf 1859747) (lf 1859747)) (node (lf 22549364817) (lf 8707745992987516633114) (lf 22549364817) (lf 22549364817)) (lf 8389566549) (lf 85771235459100))) (node (node (node (lf 900812294652502150) (lf 138550948364346) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105564995961000) (lf 792708306576998408) (lf 105564995961000) (lf 105564995961000)) (node (lf 9298167940976811278492) (lf 8117459212916736180292) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445881518900173848766)) (node (node (lf 18143619751945) (lf 131956428505132) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998078618) (lf 8191147080333092323342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443580613) (lf 1153049056546455632) (lf 16443580613) (lf 16443580613)) (lf 3211553)) (node (node (lf 88521357615247) (lf 806229005626982420) (lf 88521357615247) (lf 88521357615247)) (node (lf 1859779) (lf 8707745989688981749780) (lf 1859779) (lf 1859779)) (lf 1648386740300103726) (lf 3244399)) (node (node (lf 1384489) (lf 655411) (lf 1384489) (lf 1384489)) (node (lf 12544308434414017740820) (lf 140747824168986) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 974935) (lf 105562444922924))))) (node (node (node (node (node (lf 286725) (lf 131953073414190) (lf 286725) (lf 286725)) (node (lf 97318121824393) (lf 135804450734160) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510330671253) (lf 8781713113267584204826) (lf 121510330671253) (lf 121510330671253)) (lf 2039929)) (node (node (lf 17985404932) (lf 138551351017536) (lf 17985404932) (lf 17985404932)) (node (lf 131954281685160) (lf 7305793433487435923464) (lf 131954281685160) (lf 131954281685160)) (node (lf 69825498701915) (lf 13153992772) (lf 69825498701915) (lf 69825498701915)) (lf 70927023841345)) (node (node (lf 88520954929289) (lf 1144050653250650156) (lf 88520954929289) (lf 88520954929289)) (node (lf 16980074677) (lf 8191237152325639897102) (lf 16980074677) (lf 16980074677)) (node (lf 1941701) (lf 130856648556636) (lf 1941701) (lf 1941701)) (lf 3195179)) (node (node (lf 105014166282383) (lf 1112497969544347668) (lf 105014166282383) (lf 105014166282383)) (node (lf 1459212463387459588) (lf 8117459186528457113620) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132507192058031) (lf 3359091))) (node (node (node (lf 1204363) (lf 1135043454868357240) (lf 1204363) (lf 1204363)) (node (lf 7181131821) (lf 999920075568562268) (lf 7181131821) (lf 7181131821)) (node (lf 122609976533143) (lf 990879885126402080) (lf 122609976533143) (lf 122609976533143)) (lf 17114816747)) (node (node (lf 82814444134824463330082835) (lf 139653010145376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482901) (lf 1044909887320621064) (lf 1482901) (lf 1482901)) (node (lf 122610245099679) (lf 8781641078763290329156) (lf 122610245099679) (lf 122610245099679)) (lf 141304224555201)) (node (node (lf 10404369013426501156891) (lf 136355549610104) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 120955809267726) (lf 4228341791) (lf 4228341791)) (lf 9076870068535266164902) (lf 3440961)) (node (node (lf 18144022470681) (lf 1062947928685772826) (lf 18144022470681) (lf 18144022470681)) (node (lf 8486466154191170060422) (lf 8560280123490093989908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 141303419347121) (lf 3408255))) (node (node (node (lf 13221666949) (lf 10603560990) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 5903624711100845686792) (lf 7449468967) (lf 7449468967)) (node (lf 14698569883) (lf 7305793455477668479024) (lf 14698569883) (lf 14698569883)) (lf 16980599021)) (node (node (lf 99516071190675) (lf 1080987066340999196) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023591) (lf 8781695088973470040072) (lf 2023591) (lf 2023591)) (node (lf 53332555735073) (lf 122059079008326) (lf 53332555735073) (lf 53332555735073)) (lf 3211529)) (node (node (lf 51129237069845) (lf 1112467182413004808) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705568816) (lf 84672327663636) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7449976939) (lf 3260747)) (node (node (lf 123708011454623) (lf 107764152664132) (lf 123708011454623) (lf 123708011454623)) (node (lf 1679499) (lf 7305703371390492999706) (lf 1679499) (lf 1679499)) (lf 2023603) (lf 1638595))) (node (node (node (lf 1122313) (lf 15033172012) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 8191047997842755108872) (lf 1450033) (lf 1450033)) (node (lf 12839492372788973043740) (lf 122057602613296) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358985967)) (node (node (lf 10268893331) (lf 9298275998224501112872) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 6493974567954688507918) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 15972810832) (lf 15504007331) (lf 15504007331)) (lf 3277077)) (node (node (lf 14832345237) (lf 1071955126732570632) (lf 14832345237) (lf 14832345237)) (node (lf 141300197695665) (lf 8117360107336654782484) (lf 141300197695665) (lf 141300197695665)) (lf 200119438647340) (lf 3211615)) (node (node (lf 1482885) (lf 135802974240838) (lf 1482885) (lf 1482885)) (node (lf 5839167571) (lf 8707755000186771390490) (lf 5839167571) (lf 5839167571)) (lf 16712114389) (lf 864777999202385950)))) (node (node (node (node (lf 548871) (lf 1135009370007896122) (lf 548871) (lf 548871)) (node (lf 11879653513) (lf 135805256138832) (lf 11879653513) (lf 11879653513)) (node (lf 990909030104334484) (lf 8191147090228696973344) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153058410315284712)) (node (node (lf 1171471) (lf 15436677222) (lf 1171471) (lf 1171471)) (node (lf 417811) (lf 8191237149027105013768) (lf 417811) (lf 417811)) (node (lf 69825498701855) (lf 1062957271447371844) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 101715631349897) (lf 1080987068756918336) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980123805) (lf 891790796914212878) (lf 16980123805) (lf 16980123805)) (node (lf 57731273482311) (lf 140752387571806) (lf 57731273482311) (lf 57731273482311)) (lf 3309873)) (node (node (lf 122606218076311) (lf 1062947928283119636) (lf 122606218076311) (lf 122606218076311)) (node (lf 14295834821) (lf 999880487445594132) (lf 14295834821) (lf 14295834821)) (lf 1144046262788374758) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 10200907800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965354530) (lf 1153043562411065438) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794139) (lf 1153009474127659040) (lf 1794139) (lf 1794139)) (lf 16846119099)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 122054918258696) (lf 1515699) (lf 1515699)) (node (lf 1008928926708973726) (lf 9445732872617296904260) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9482770506747171700960)) (node (node (lf 120407194837147) (lf 1080987070233313366) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575611) (lf 130851414065166) (lf 12953575611) (lf 12953575611)) (lf 16175145191) (lf 3195205)) (node (node (lf 53328528793625) (lf 882803943993278496) (lf 53328528793625) (lf 53328528793625)) (node (lf 128106595147913) (lf 8781650059574266019860) (lf 128106595147913) (lf 128106595147913)) (lf 1153054011731837104) (lf 10201686040))) (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 81372987424776) (lf 131403519221927) (lf 131403519221927)) (node (lf 68725987057755) (lf 8191237171017337569328) (lf 68725987057755) (lf 68725987057755)) (lf 141304224653533)) (node (node (lf 117108525703317) (lf 1117024659453181980) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543157) (lf 7231790287708884205582) (lf 4362543157) (lf 4362543157)) (node (lf 123710025212065) (lf 8191345269503022563398) (lf 123710025212065) (lf 123710025212065)) (lf 3195149)) (node (node (lf 6241394717) (lf 882803942382665736) (lf 6241394717) (lf 6241394717)) (node (lf 12953575585) (lf 9445426601454356086804) (lf 12953575585) (lf 12953575585)) (lf 1007723) (lf 3211601)) (node (node (lf 864779649745649816) (lf 990899682174271556) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1794187) (lf 8191147086930162090010) (lf 1794187) (lf 1794187)) (lf 1859795) (lf 15033983072))) (node (node (node (lf 110511187370117) (lf 17046683692) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416605737) (lf 7231844327605877866504) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103322218709) (lf 8191345257408394657840) (lf 139103322218709) (lf 139103322218709)) (lf 141304358756543)) (node (node (lf 10671546515) (lf 109963242799148) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 8117288046444081840142) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1908963) (lf 1062970465587003472) (lf 1908963) (lf 1908963)) (lf 3195163)) (node (node (lf 52229017165851) (lf 135799216144398) (lf 52229017165851) (lf 52229017165851)) (node (lf 565315) (lf 8781442893991406600212) (lf 565315) (lf 565315)) (lf 16175177933) (lf 3457383)) (node (node (lf 15503532199) (lf 999907980940656710) (lf 15503532199) (lf 15503532199)) (node (lf 14295916691) (lf 1044919782925271066) (lf 14295916691) (lf 14295916691)) (lf 16980549813) (lf 1134993976845107230)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135012668542779456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222793) (lf 140754065293392) (lf 101716705222793) (lf 101716705222793)) (node (lf 1098999269653250196) (lf 8191237162221244547104) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153058410315186360)) (node (node (lf 1215997190170861574) (lf 17047289982) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466515) (lf 9445615746041636225032) (lf 1466515) (lf 1466515)) (node (lf 12913288357932669026390) (lf 122058944790596) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 141304359002337)) (node (node (lf 828750302635278472) (lf 1117024661869101120) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1135012671697354908) (lf 9445624756539425865742) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 131407277777095) (lf 140753327095916) (lf 131407277777095) (lf 131407277777095)) (lf 3359031)) (node (node (lf 122608365592719) (lf 1112496870435356698) (lf 122608365592719) (lf 122608365592719)) (node (lf 1468229559387742274) (lf 1153002877057892372) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1144045712696983726) (lf 3449251))) (node (node (node (lf 4630585349) (lf 86871887822876) (lf 4630585349) (lf 4630585349)) (node (lf 892973) (lf 7231763262812585050120) (lf 892973) (lf 892973)) (node (lf 6376087579) (lf 129753110380576) (lf 6376087579) (lf 6376087579)) (lf 70926889492573)) (node (node (lf 1220629) (lf 1080987066072563736) (lf 1220629) (lf 1220629)) (node (lf 2023609) (lf 8191345235418162102280) (lf 2023609) (lf 2023609)) (node (lf 1843297) (lf 13288210502) (lf 1843297) (lf 1843297)) (lf 9482770504547611443392)) (node (node (lf 8043618172539944263818) (lf 1144046261780856928) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 9445723835731228196878) (lf 12819325103) (lf 12819325103)) (lf 136904835915945) (lf 3162439)) (node (node (lf 53330676293657) (lf 1153057305031344160) (lf 53330676293657) (lf 53330676293657)) (node (lf 1044945627757707400) (lf 7231844337501482516506) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 111830139851395718072385586) (lf 11275427880))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 8707529810309797806088) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 8707755012281399296048) (lf 68725718605853) (lf 68725718605853)) (lf 16980549869)) (node (node (lf 7822122132367603810436) (lf 1080987066475216926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543129) (lf 8707529813608332689422) (lf 4362543129) (lf 4362543129)) (node (lf 123709958095008) (lf 8781650087062056714310) (lf 123709958095008) (lf 123709958095008)) (lf 3326221)) (node (node (lf 10805813403) (lf 98415418146824) (lf 10805813403) (lf 10805813403)) (node (lf 141300197744801) (lf 8117288049742616723476) (lf 141300197744801) (lf 141300197744801)) (lf 16040943843) (lf 3342673)) (node (node (lf 1008911880453062808) (lf 1062957276212330564) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15906480325) (lf 107762474844186) (lf 15906480325) (lf 15906480325)) (lf 8389599349) (lf 16912572540))) (node (node (node (lf 900803497552822404) (lf 13423296570) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783081) (lf 8707583853505326350344) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298167940976811344076) (lf 8781713125362212110384) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445881521099734106334)) (node (node (lf 14429642887) (lf 1144019866924613676) (lf 14429642887) (lf 14429642887)) (node (lf 16845889723) (lf 792711605111881742) (lf 16845889723) (lf 16845889723)) (node (lf 16443613417) (lf 1071978764487606352) (lf 16443613417) (lf 16443613417)) (lf 3359007)) (node (node (lf 86440483642843358226989070) (lf 1112518859862933518) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1614019) (lf 8117450179329202356244) (lf 1614019) (lf 1614019)) (lf 1957999) (lf 3309933)) (node (node (lf 15503581351) (lf 1112519963132674118) (lf 15503581351) (lf 15503581351)) (node (lf 8043744303020015894674) (lf 122056126218266) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991351) (lf 864783496760524840)))) (node (node (node (node (lf 1335429) (lf 1117015862219309152) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 15838666860) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12618104422856248573974) (lf 891800692518862880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114833147)) (node (node (lf 95668115988618) (lf 139652339056726) (lf 95668115988618) (lf 95668115988618)) (node (lf 11363716797751741530132) (lf 9445624753240890982408) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 140202833862871) (lf 140750642741316) (lf 140202833862871) (lf 140202833862871)) (lf 141304224751841)) (node (node (lf 50029859676187) (lf 9372062987713613070400) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1044913185855504398) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 9445777921807710224476) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 8191210140627843104910) (lf 12013748250) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023044231) (lf 129752305074196) (lf 127008023044231) (lf 127008023044231)) (lf 132507192074417) (lf 3416479))) (node (node (node (lf 10000343173) (lf 16107405340) (lf 10000343173) (lf 10000343173)) (node (lf 3288719375) (lf 8190993954647226564616) (lf 3288719375) (lf 3288719375)) (node (lf 14832853147) (lf 8560280130087163756576) (lf 14832853147) (lf 14832853147)) (lf 14020102025499227553884)) (node (node (lf 83417800140907063963435012) (lf 1035937875927810076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564839) (lf 9445723832432693313544) (lf 1564839) (lf 1564839)) (node (lf 70925010329681) (lf 1062958370958999622) (lf 70925010329681) (lf 70925010329681)) (lf 3318163)) (node (node (lf 18143888236565) (lf 1135043461646352504) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 6493947549655459119124) (lf 17114325167) (lf 17114325167)) (lf 16712016041) (lf 3342663)) (node (node (lf 106113677910173) (lf 12013928496) (lf 106113677910173) (lf 106113677910173)) (node (lf 181426532859970) (lf 8560009910810986151962) (lf 181426532859970) (lf 181426532859970)) (lf 2007251) (lf 12080734260))) (node (node (node (lf 11208351879) (lf 139649252048936) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 7305604282303086018568) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68725718556701) (lf 1044931877553176624) (lf 68725718556701) (lf 68725718556701)) (lf 2089087)) (node (node (lf 7822230220957885309060) (lf 9371810772940340330536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 693632413309550606) (lf 12416622745) (lf 12416622745)) (node (lf 1892579) (lf 14764703824) (lf 1892579) (lf 1892579)) (lf 3260687)) (node (node (lf 14832345243) (lf 1112510063367127048) (lf 14832345243) (lf 14832345243)) (node (lf 12953460897) (lf 8781370836397368541204) (lf 12953460897) (lf 12953460897)) (lf 200119438647402) (lf 3195229)) (node (node (lf 1384611) (lf 1112519962998456388) (lf 1384611) (lf 1384611)) (node (lf 22549364817) (lf 8781532969282489057306) (lf 22549364817) (lf 22549364817)) (lf 8389566517) (lf 864776899690758172))) (node (node (node (lf 900812294652502148) (lf 13423345728) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1080969475564880040) (lf 96766150443016) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9298154428528259072156) (lf 8191246189211708604484) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9408965512754617893054)) (node (node (lf 10330428900450345598996) (lf 136355548954668) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953542837) (lf 7305793436785970806798) (lf 12953542837) (lf 12953542837)) (node (lf 2007273) (lf 1153052355081388112) (lf 2007273) (lf 2007273)) (lf 3277089)) (node (node (lf 105014166282395) (lf 1112477078823108628) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 8781532965983954173972) (lf 1613893) (lf 1613893)) (lf 1648386740300070958) (lf 3285391)) (node (node (lf 57727649128457) (lf 1466448) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510330785989) (lf 8707854079378573721626) (lf 121510330785989) (lf 121510330785989)) (lf 2040055) (lf 123154631229484))))) (node (node (node (node (node (lf 548869) (lf 1008905281906409524) (lf 548869) (lf 548869)) (node (lf 128104984289447) (lf 122057803939920) (lf 128104984289447) (lf 128104984289447)) (node (lf 134705007206549) (lf 792721500716531744) (lf 134705007206549) (lf 134705007206549)) (lf 13872528070710259515448)) (node (node (lf 17985536004) (lf 139650862661696) (lf 17985536004) (lf 17985536004)) (node (lf 434227) (lf 882780299124572168) (lf 434227) (lf 434227)) (node (lf 53332690034719) (lf 990899676335702084) (lf 53332690034719) (lf 53332690034719)) (lf 70927023808609)) (node (node (lf 88520954912905) (lf 1144052852273938476) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980074653) (lf 8560172033800502018062) (lf 16980074653) (lf 16980074653)) (node (lf 2007237) (lf 140752253354076) (lf 2007237) (lf 2007237)) (lf 3309867)) (node (node (lf 122606352326799) (lf 98416223453204) (lf 122606352326799) (lf 122606352326799)) (node (lf 117111747322053) (lf 8707754996888236507156) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735727) (lf 3424627))) (node (node (node (lf 1335435) (lf 1144050654123114616) (lf 1335435) (lf 1335435)) (node (lf 1342104577880981538) (lf 1112518865097424988) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1108007568553951382) (lf 999887084515360800) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816731)) (node (node (lf 10134659219) (lf 16644964472) (lf 10134659219) (lf 10134659219)) (node (lf 2007221) (lf 1062924286098538504) (lf 2007221) (lf 2007221)) (node (lf 140202699612319) (lf 9445723865418042146884) (lf 140202699612319) (lf 140202699612319)) (lf 141303956250849)) (node (node (lf 10404369013426366930962) (lf 138554572865660) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341883) (lf 122055320911886) (lf 8523341883) (lf 8523341883)) (lf 9076870067985174806694) (lf 3522881)) (node (node (lf 35736342749213) (lf 1112518860668239898) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035945575395639430) (lf 8707854076080038838292) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 141303419314353) (lf 3441023))) (node (node (node (lf 1613957) (lf 102265185058846) (lf 1613957) (lf 1613957)) (node (lf 4228243471) (lf 6493920521460625080328) (lf 4228243471) (lf 4228243471)) (node (lf 16846119067) (lf 882802289357127728) (lf 16846119067) (lf 16846119067)) (lf 16980599005)) (node (node (lf 99516339626131) (lf 9150593952646429409308) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023575) (lf 9445795890026731372552) (lf 2023575) (lf 2023575)) (node (lf 70925010313249) (lf 129755660517446) (lf 70925010313249) (lf 70925010313249)) (lf 3227913)) (node (node (lf 6241361947) (lf 806225706286743560) (lf 6241361947) (lf 6241361947)) (node (lf 11806492703664705568800) (lf 8117261028144852451348) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8255283307) (lf 3293515)) (node (node (lf 123705863938201) (lf 135802840023108) (lf 123705863938201) (lf 123705863938201)) (node (lf 1794243) (lf 792718202181648410) (lf 1794243) (lf 1794243)) (lf 2056419) (lf 14228217940))) (node (node (node (lf 1188963496369373188) (lf 1966124) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189365801) (lf 8707556831907562078216) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709890978005) (lf 129754184122416) (lf 123709890978005) (lf 123709890978005)) (lf 141304358985951)) (node (node (lf 10671562903) (lf 9372080988917983051816) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 7231844330904412749838) (lf 12416524441) (lf 12416524441)) (node (lf 15772442787) (lf 17180917840) (lf 15772442787) (lf 15772442787)) (lf 3375385)) (node (node (lf 990879889489084564) (lf 1112519958971924488) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197695649) (lf 8191147083631627206676) (lf 141300197695649) (lf 141300197695649)) (lf 16175177963) (lf 3318163)) (node (node (lf 98967322116228) (lf 13289021510) (lf 98967322116228) (lf 98967322116228)) (node (lf 6107619411) (lf 10335420442) (lf 6107619411) (lf 6107619411)) (lf 16712114357) (lf 1008893187278503966)))) (node (node (node (node (lf 286739) (lf 1008911878976176192) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 129754385449040) (lf 15637815465) (lf 15637815465)) (node (lf 1098999269653364884) (lf 882793493264105504) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445854497302812360888)) (node (node (lf 148436083138566) (lf 1966280) (lf 148436083138566) (lf 148436083138566)) (node (lf 1482931) (lf 8560172030501967134728) (lf 1482931) (lf 1482931)) (node (lf 69825364451415) (lf 1071964470836330564) (lf 69825364451415) (lf 69825364451415)) (lf 70926889590849)) (node (node (lf 720660063086346376) (lf 9150593972437638709312) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980025501) (lf 108861181181966) (lf 16980025501) (lf 16980025501)) (node (lf 61029942616135) (lf 129757942218856) (lf 61029942616135) (lf 61029942616135)) (lf 3391797)) (node (node (lf 105014032031887) (lf 1112518860265586708) (lf 105014032031887) (lf 105014032031887)) (node (lf 14295867589) (lf 1044916484390387732) (lf 14295867589) (lf 14295867589)) (lf 1080995317913796782) (lf 3375481))) (node (node (node (lf 1089541) (lf 13423018008) (lf 1089541) (lf 1089541)) (node (lf 1342130966965370914) (lf 1153057309192093790) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6376104027) (lf 120957017227296) (lf 6376104027) (lf 6376104027)) (lf 9372081034554964132026)) (node (node (lf 14161207443) (lf 139654620758136) (lf 14161207443) (lf 14161207443)) (node (lf 1564857) (lf 129751499767816) (lf 1564857) (lf 1564857)) (node (lf 1144037465621479582) (lf 8781695121958818873412) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9482770506747171700928)) (node (node (lf 102814874558611) (lf 1080990369439334496) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575599) (lf 140747018862606) (lf 12953575599) (lf 12953575599)) (lf 15638257865) (lf 3227973)) (node (node (lf 53330676293663) (lf 135800424103968) (lf 53330676293663) (lf 53330676293663)) (node (lf 128106595131529) (lf 9445732846229017837588) (lf 128106595131529) (lf 128106595131529)) (lf 1153054011731804336) (lf 10470121500))) (node (node (node (lf 1543626759) (lf 136350046027806) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 8117233999950018412552) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332555816989) (lf 8781532981377116962864) (lf 53332555816989) (lf 53332555816989)) (lf 17249050861)) (node (node (lf 99516071190661) (lf 1135039057962696732) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 666610815545278478) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490593) (lf 8707854103567829532742) (lf 141302345490593) (lf 141302345490593)) (lf 3244301)) (node (node (lf 6241361941) (lf 1112496869227397128) (lf 6241361941) (lf 6241361941)) (node (lf 17248559295) (lf 7231844334202947633172) (lf 17248559295) (lf 17248559295)) (lf 16040960235) (lf 3244369)) (node (node (lf 8265006124671624773784) (lf 1112510067393658948) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1925259) (lf 8707655920994969059354) (lf 1925259) (lf 1925259)) (lf 1859763) (lf 1966219))) (node (node (node (lf 110512261111941) (lf 16107552814) (lf 110512261111941) (lf 110512261111941)) (node (lf 1369121227842879528) (lf 720650712538939400) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 123709890928797) (lf 8560280138883256778800) (lf 123709890928797) (lf 123709890928797)) (lf 140204578824415)) (node (node (lf 14429642899) (lf 131954280759340) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 8707583856803861233678) (lf 1531963) (lf 1531963)) (node (lf 15906660549) (lf 1071977664975962192) (lf 15906660549) (lf 15906660549)) (lf 3277083)) (node (node (lf 52229017165839) (lf 12013649934) (lf 52229017165839) (lf 52229017165839)) (node (lf 581699) (lf 7305793440084505690132) (lf 581699) (lf 581699)) (lf 139104396091597) (lf 3178861)) (node (node (lf 11745419427) (lf 1112511167039520838) (lf 11745419427) (lf 11745419427)) (node (lf 14698602707) (lf 1062934181703188506) (lf 14698602707) (lf 14698602707)) (lf 2007253) (lf 1144001176099864606)))) (node (node (node (node (lf 1106053) (lf 1144019867797536832) (lf 1106053) (lf 1106053)) (node (lf 128105521225897) (lf 14765416540) (lf 128105521225897) (lf 128105521225897)) (node (lf 1761367) (lf 8560172043696106668064) (lf 1761367) (lf 1761367)) (lf 8523849851)) (node (node (lf 96217938911367) (lf 123159530176596) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 108860778528776) (lf 1482805) (lf 1482805)) (node (lf 12913153249393756520478) (lf 127556503011396) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 141304359002305)) (node (node (lf 828750302635262088) (lf 1135039060378615872) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138551351525532) (lf 9530114062) (lf 138551351525532) (lf 138551351525532)) (node (lf 131407277777063) (lf 140753461313646) (lf 131407277777063) (lf 131407277777063)) (lf 3408183)) (node (node (lf 7010483411371519295630) (lf 891811142845382682) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468220762288046086) (lf 120956211920916) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 141303419363565) (lf 3187075))) (node (node (node (lf 172037) (lf 13423050780) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 639585919246123016) (lf 7315267629) (lf 7315267629)) (node (lf 14967087323) (lf 130852622024736) (lf 14967087323) (lf 14967087323)) (lf 68727329366109)) (node (node (lf 15944596496403) (lf 8264852999531353325596) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564851) (lf 8560280116893024223240) (lf 1564851) (lf 1564851)) (node (lf 53332690051153) (lf 990900775847329862) (lf 53332690051153) (lf 53332690051153)) (lf 9482761497348356702400)) (node (node (lf 8043618171440365453450) (lf 9298276029010826690656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 8781713106670514438158) (lf 12819325087) (lf 12819325087)) (lf 16712081641) (lf 3211591)) (node (node (lf 10625756950164884652056) (lf 1112496871911751728) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 127556839325832) (lf 720660608143589402) (lf 127556839325832) (lf 127556839325832)) (lf 2023669) (lf 1138732))) (node (node (node (lf 11208302727) (lf 16107503656) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 8781316786604770230280) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725987057749) (lf 11811815472) (lf 68725987057749) (lf 68725987057749)) (lf 16980549853)) (node (node (lf 7822230220957885309074) (lf 131952669982760) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705081) (lf 6493947546356924235790) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564941984) (lf 9445732873716808532038) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162383)) (node (node (lf 121506840682651) (lf 135798813491208) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526449) (lf 8191075026037589147668) (lf 12953526449) (lf 12953526449)) (lf 16846282987) (lf 3375445)) (node (node (lf 1335331) (lf 1071964470836232243) (lf 1335331) (lf 1335331)) (node (lf 15906611405) (lf 8117450182627737239578) (lf 15906611405) (lf 15906611405)) (lf 8121131093) (lf 17046790270))) (node (node (node (lf 900812293645844612) (lf 123157785346106) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607919) (lf 8781370829800298774536) (lf 132504104607919) (lf 132504104607919)) (node (lf 8265136760400524181660) (lf 891820483728162884) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445881521099734106302)) (node (node (lf 7895918115861830975622) (lf 16107765804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845856923) (lf 96766553096206) (lf 16845856923) (lf 16845856923)) (node (lf 15906709701) (lf 1153043558988234832) (lf 15906709701) (lf 15906709701)) (lf 3490079)) (node (node (lf 86441664369572614550798358) (lf 1153019920428040206) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 8191237155624174780436) (lf 1630403) (lf 1630403)) (lf 1648386740300103782) (lf 3342701)) (node (node (lf 15503515783) (lf 1153030368271532102) (lf 15503515783) (lf 15503515783)) (node (lf 1744981) (lf 129752707727386) (lf 1744981) (lf 1744981)) (lf 1040503) (lf 1008898684836642856)))) (node (node (node (node (lf 1138823) (lf 1135030260728823904) (lf 1138823) (lf 1138823)) (node (lf 3154485283) (lf 16577822828) (lf 3154485283) (lf 3154485283)) (node (lf 122609976631495) (lf 108862389141536) (lf 122609976631495) (lf 122609976631495)) (lf 16980599019)) (node (node (lf 783713206178758790) (lf 16107962464) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515701) (lf 9127460872) (lf 1515701) (lf 1515701)) (node (lf 123710025162911) (lf 8191345268403510935620) (lf 123710025162911) (lf 123710025162911)) (lf 141304224751809)) (node (node (lf 50031738724379) (lf 9372081002112122585152) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 1062927584633421838) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394310) (lf 8781713149551467921500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 990890334647713818) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035945575462789314) (lf 130851816718356) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 141303419363505) (lf 3539325))) (node (node (node (lf 1122437) (lf 136349911810076) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 8707502788712033533960) (lf 7449485359) (lf 7449485359)) (node (lf 14967070931) (lf 8707854082677108604960) (lf 14967070931) (lf 14967070931)) (lf 14020102025498824900700)) (node (node (lf 83418980732527781374738436) (lf 8265096193911231774748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564823) (lf 8707863076682223829000) (lf 1564823) (lf 1564823)) (node (lf 53332689952801) (lf 1071965570347958342) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 2214830107) (lf 1144050660901109880) (lf 2214830107) (lf 2214830107)) (node (lf 17114325151) (lf 7231817312605183361044) (lf 17114325151) (lf 17114325151)) (lf 132506789159081) (lf 3162443)) (node (node (lf 123705863954589) (lf 1112510066051481648) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679555) (lf 8707583863400931000346) (lf 1679555) (lf 1679555)) (lf 2007219) (lf 12483387450))) (node (node (node (lf 13355835527) (lf 11677319212) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731410574) (lf 693629114774667272) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12839492374438441861204) (lf 1062946276331094064) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023726687)) (node (node (lf 2080579607) (lf 131954818482216) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 84671925010446) (lf 16711622837) (lf 16711622837)) (node (lf 1925347) (lf 14898937936) (lf 1925347) (lf 1925347)) (lf 3326223)) (node (node (lf 10805813397) (lf 999897532694511624) (lf 10805813397) (lf 10805813397)) (node (lf 17248559281) (lf 7231916391796985692180) (lf 17248559281) (lf 17248559281)) (lf 200118431989804) (lf 3277149)) (node (node (lf 1482915) (lf 1153029268759904324) (lf 1482915) (lf 1482915)) (node (lf 2752593) (lf 9445615755937240875034) (lf 2752593) (lf 2752593)) (lf 7852433461) (lf 1008892087766876188))) (node (node (node (lf 1171595) (lf 123158187999296) (lf 1171595) (lf 1171595)) (node (lf 131953275027624) (lf 8117360100739585015816) (lf 131953275027624) (lf 131953275027624)) (node (lf 9298167940976408625308) (lf 8707755023276515573828) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2105473)) (node (node (lf 10330428896601853558792) (lf 138554572242988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953542813) (lf 882783597659455502) (lf 12953542813) (lf 12953542813)) (node (lf 1908933) (lf 122060555403356) (lf 1908933) (lf 1908933)) (lf 3326241)) (node (node (lf 122606352326811) (lf 882786895388893204) (lf 122606352326811) (lf 122606352326811)) (node (lf 178126521409602) (lf 9445615752638705991700) (lf 178126521409602) (lf 178126521409602)) (lf 140203907735787) (lf 3309935)) (node (node (lf 10920940896786848227366) (lf 974928) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 121510330785941) (lf 8707863086577828479002) (lf 121510330785941) (lf 121510330785941)) (lf 2089207) (lf 16106676268))))))
set_option maxRecDepth 524288 in
private def p26646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a243f585fd1bea3732065c471079a37cc3e08dcd0cfe177c0d1808115f61ec46e187d509960c840b3869d016a033406587d30f8e1ef416b85d71b5911c62ef81a31b9e36ec3ea8695034611c426d4df585d635426f8c07f1be137ce2578afa9be32bdc1248c689bdb020403f83311ba303cc0cb4dcf9ba21f0234cc3330d320daa2efc5df0f92373c6f98ded1bea1eb26f6cafb1be6373c2ef81a31be237b257dc1a3010201fc0cc8afa9beb01fc0d18081035a1ec4198819705fe0b0c3db87bf04b208843dd4df185c637c406681109be7177c3188bcb879a0f143d7847b179537c601480270032007c0758d7e9bdb177c3e48631079a0f1423a87c708ae318a6e7c5df03461f243e086911ba2373c0da81b31bc21eb43d780e71bda04422efc5df1bdf020403f8af702d62f222efc5df0f6136f603f832f1b792f2e04086ab827e05345e542f185120bc22efc5df1bde1f0435587ce9bdf068c2ef87190f813786040807f0fc70acc15781968e33020403f8de08bbf068c38c8c6b0d0a177c6dd87d68bbf177c3d847a1863e0c8c3f187130fdd1c6633f85df0346020403f87b11b76066424087d70bee185c38c83230cc61eb43d082d50f461c841a247198fae185c2fb8081034601fc0cc848101ce065c157831d066e04443df8ded0cc60a243d787a50f3a1c6409f82f09bdb020403f80e7032e0c740cc84810fae34942fb86170cc61c846bdc7a30f41177e6bd8341034602040b483211bda19fc6e68dc302ce02d406580cd0f7a1f1c16685df1b5b0a746d683449bdb35ec0d184da9af737b46f784cb18d63734342868f0f9e1f5c3e985ff0a6e35ea6f7cded15f71ec456bc08100fe2b5c5e6816b15f52b5e040807f02da05bc56b4ded8346020403f8dbb0332132c63586850fad204e0ce88129bd717f4174860e9bd310d40b881229bcf0afc1b54de58146048a692c08100fe039c06581970f7a0cc469287c08e5b1e6439647738ee60e0a6f1c65908f53786198836b0566065a6efc1231bbb34e43654381870202126edc0f31bb30fa421443818702375e36a871f0e65375619d82590586065a36dc7390f1a1b6a6e9c7630f2e1d2a6d9c07f1b651c9e39387290f3d37460d180810052009c00c801f00fe373c0cc84a9067e065c6bf87c9036a1eb26e7c7b1035e1f226e6c7b103561eb26e5c0bb0539372619d825888e311c46e14dc783c20c426e1c7af1b861ec26dcc147167d29660a38a589b6f09a43dd4db58f821f4c34487d684eb0cbc0f5827504b1369e2fe853d0c1d208e2fe8da6902317a42b5865a8f1f07ac12c429b8bea0b4414d4759867a163a38ac81910461a4c40844a39b6a128a380c78f0eb107fe0ff82ab0e2a1c026dacdb51b6d1c4e19c8db88d7f1afc389429d850e0a726e2c5ff0c3a19d26e1c1a70f813706300852d1b5d1e3e3d1878e9b7f1f5434787c09b7b0dac15882589b77020403f84a1033136e604082910c520bea6dbc8170d2620823c9c7250f2a1e4a6dac6870d12203a6d9c58704b9182618587fb0d261ff214dc60905361e463878790833b067440f868f101d06763468693102906660cc82bf033936c60db86cd0f321bea3c2c5c70cb51e0e35f87268edb1e0c3b646e78bfa179c16f860e8d831b043c285b484bf097c37346e98e1e1ba26d7c4dd0a4536b6391870f8f3a1c3a6d5c6290cf136a607e82ab0e2a1b9a6d3c5e10c1d36962e582c89b4717fc19e86790cf6172c12682c89b4303dc1644b3b829a2cea6cfc147027e2d52696c2911a59209e14885ff0c52174a412c825104e1a144094d2d8c5234b26cec6911049366e11a85490ac1097e3d1875884bb097415e825e9b3302fc39886e58efa1b926cbc3e90821365621e81329b27180c07583e9084d35e62fe85e31b0123762fe8d7891b718040f884e50a41045e2dc85c9081d043e08b82b3021d236646e88d90d0e236a6c8c915127a1a1449f4d8f82c2101423b4d8d8bde14226c5c2e704390d9617181c102290d4e1b2835305911dce3b9872f8f1a1cba20ec5fb08393626172861487470ddc1d144a3904e20743458812882b180c2bf83d107de128c3138427057e19e2206c40d0b7a10526c3c5b90b92102a6c2c0eb0229360e14a80ed1a5d14960f685249b030ba43094d7f81ce039425683cd005935f606884109af70bac30a4d7985d6184a6bbc07f013535d60fa84dd0a4135ce2f1860c9ae303cc254833f084e172433c4d6f810e09bc6b6c6cd0f321c2a6b5c07f0132026c03b807501e60cec1738d2e8e071e5c3814d6986da00d41c14d678da235963be875e9ac705ac383c051011d1af635e87069ac3153c1e84d5f820e034a6aec3830d771aec3974d5b887e174a382c7990e09356612080909a6b024469a87049aaf110c1e84d55809a01a26a9c54b047e08a26a8c5e10c21353e10c80769a9b0b8c1b546bb8d761b3c04347358f2e1cd26a5c023003a01da6a4c5490abd1c563d187149a8f083403b4d4580a202426a1c21300ed350601c80869a630cfc30e8d309a7f1b2c69ec7970dad34ee08282c89a731e5c3754d378dda34d63cc86d89a671dd43b386d288330f9420c4d318bfe128434a86789a5f18040f682c89a5b0ce417d4d2b83ba078c01645278bfe162c0fa85269a5307b42904d27850e0a6a103c217040e0b22692c2cd0689) (q (ReplayFast.packedGroup 6 0xa4417d467d8bfe19f233bc5ff0ced04ce040813287eb0de41fa46138bfa184a307c5fd0c1d18362fe860c87230dd41c8467b8bfe19ea059c2950165148e30085228a3f180428f45cf8c0234a2290c6010a410e961bb83a487430ddc1d0409980fe0262213c603084d10ae301842a8b8b17142e747e786ea1f9a3d0c3210f4114f629e8d789c9b0fdc23b4ddf8286028c6ef808a83f314740fc4e4b85920424724c2a301a5391e39686c48ebb10ec3ae48e780fe239a3bfc24b05911d9e3b3877e9c8b13ac27d85d28e4b152411a87249c87197c2bd47ed886e13343f64e4184a6163a71fc20d04f538de0838e369c7b0d8c71cc0551c7138ee1a88251050538e602b82c89c6f38dc06a41ff85b207fa71bc02100e538d601c8e309c6700c471846c98e3e1b22718c3df1c5f1d3403ec6cd010901ee03d801700f938860268dce813701fc02e8255013537e60c582c88ebb10e42e946fb8eba1e6437d81b88437086c16446ed8f321bb26b6c07f088606446b64df58d8a1b363cc86cc9aab00c46aa477d810237d23afc75f0efa1cc26b6ce210265239e0bd8df891cb189c1a44273806207f40438d6d04e5238e47288e30d0e239a716c053007a01ca715c5c70aae148c2ca4e29898e118a6e8c33b1ba1389e00282289c4b0fa42e94d5583fa3552711c02303cd388601080988def1dac37b4d5d807235723b8c7710f321d3270ec3d31c391dce3b9855e9c3b0dd470e84749c3f100c1fe8e1686cb039c1b24e1d88060ff470c4ddb9bfa19a425586031bb51b8e3c686e28dd71bac3cb872a9c3707ac12d4bcb886e2f2a37fc71f0dfd386670b83d09bb3180c6ec4e178aae15542e94e15830e36aa04ec07f013936ae2678daa9c2719cc2574e118cd216426c7c3d31b1d383e1bd85d29c1b042c1644e0b820e01d2704c0531aed1b5638f86d49c0f13241f146fd8efa1bf2702c70b04e1380e3cc875c9c0310fc214c603085137fe21b84ae9bfb10dc33484cb095d37ee0408df9815236526fbc07f00a602626fac0a9088604ca6f9c031010d37c630185ff096537be1e08ded8c0617fc25545cf8572173c2904dd5842201e26e7c03100d1373609f87e50146377a377c77d0ddd2bb62628d0495c32b84576819117752b860c3817f15c1370e2cf85909b7713146084dab8cd212ba6cec04100f135be02c83ab0745354612c85949a4b00fc03949ab904a021a1b3cd3301110d561aa836705910efe1df83c510530a54149802c904b34cc2b0481799fe13146184815806207f46b748138a2a0ea41d1480d8d6e161c358480b89863272386c7670e19202633486ac8fdb061c25647eb8eaa0f721c0c03907011fa610d810b00f11f9e02283d3080a0e423f2c037029202123f0c07700ea0b9c08847ab830206141644775898a0f8a392c03701161c46699855e8d4f1d9c3ba457f8afe0f4233cc0ef084d18162ff83391b550d262ff867885530ba410e40cb863a032c1e683c50032009409d87ab1a4a0aa4150831501a61c4c08482eb15f63784308847b18d620543d842a993560aa41a486050fd61c4435387e88e2326ac30287ed02760f341e2847b10261f9a302c2a913561eac09d831d01960f341e2881508f6074457d4349855226ac3d5831d0c0a1c941a487e50236205438888088e4b0aa44d587ab063a1fb408d8815101a1c4638986b086930aa433f80cb05ae0d2439287950e2218144d58d25016a1eac18e85d5053a202c38986b1102a0a943f04815819601fc40a8ae515f605c42658c0c902b01fc26784d1028e2be40b88c6c9017349409d831d15ad0aa64d587ab063a31ac1548d51023618443898809101a1a3c4054611904a20a440a8681102d0aa6692813b003200942fe86110552179406d48298d121a3c41449ab8f5626ac0a38c629027116c63146d780ce1b5c3cb86c2833b204c0ce8d9d10392bee0a38c0a9357349409d831d01960f341e2847b08fa101c6dd84cd099612844d58afb18d536ee1e283cd027611f4692840708f60c74040807f033213446358dbb03420b0419f8afa9b7731ac18e82c70c2236b26d9c2b3055e06826d6cdbf0fa535463f287ed0d1e1faa692c7ab02862d8a5e5c4cd08f52bee3088db48e931d241de4ad7854a0c523d5c08117911e0e396874c8e3300e4363c0870d4b0f742efc6d50e3e1d52238c5fd0c210c7618e80810bbe31ac3ea8471039207143d787b106b20d3435287bf05221c4c17d87d70b8216e434086110fa51a96040811b179111c63ea85df18d61f2434187d70f9e1c4c6d984708d3b1e3436346978fa61a343e446158bfa18522efc3610639128e12c81f50b1911c63dd87bf04421eda18ecc090197177c3ea831d061a032a18ecdef0196068c34e84710946032c0d18697063a2bea34ecbcb0947177c3ea8def0196068c35284718e321ec218ec3cd095e37b425540cb8bbe032c3ea41b58f321dc2065c4710346032c6f0869d0946068c040807f079a066425580f3032e0cdc18e84811bc21f243e087d70f7e06cc0da85f70c361ebc3d6866302221eac3c18d24894719fc3f784a28d3b177c3ea80cb03461a746f08471079e2b5c63586a10b2237c43dd4ad78cfe36d43f7c5fd1aa11a76040807f1ba9032e23880cb0f8231ac2ef83cd0d3a2b5c25987d70d12180c6e687d31bea1f5234ec7ef0fda) (ReplayFast.packedGroup 6 0x1d52052c0a505553e0e33484b09f03013475ec0311d793dfe39c874e9efb1dc41ef4ec99d92385a7bdc0311ef30f7c2ef80869eef10cc38b4f75830e36ba7b9c187095d3dc66d782530f560d8c105827a9edf00dc0434f6d89ba0e8a6eac10b1ba93dae265847a9ed3002c7aa4f6786ee38627b2c51905911dce1b687729ec734f43834f61804201e2734c443033d1df62a785908e9306443be4709814e0b22370ce690dc1003e2a487490de21c240074f5f8efe064e0c980989ebb1cb41c1400f801e048a277c441087e13ba7adc5490d711cfe39c873e9eb3152438b4f57876e1f9a7aac549046608a27a9c54904513d46177822c8f1b01641d1878d0741003e00782289e9f0fe4737875f1d453d361248d449e970b0c12d4f4988f611dc2f5861f0ba53c660518f188cef18a419c86769e8f0cdc09b4e6f807639ba7a2c7470c7113be27785010ba53a7602680331cbe3a747794f4387561f9a79fc0530efe081479f4f4185923cfe0858e2c9e7b03cc2154f3b8a8a157a10dc20904353ce639b8f378d9a1f9279ac4350d713ca60298f291e593cce054802d03b20b240c7824f013d1dfe04c877f1aed3cc612a825705913cbe1ff8ee09e5b014c72e4f2b832606541644f29813235dc08581030eff0cec3bf4f27807e014c6a34f2587e210a2751c4bb1d453c8e11c8d769e43056c05481369e3f1b3472c4f1d81563c6e20f83f48e3b077c01645b58e3a16d278cc16d086a048a75ec1491d7a3bca78bc05b00ba0b2278ac447088a39ca6fcc18f1bf13c4e77083d09e23100473946dd886605ac36e81229e1f042c71c4d579c2e355a786c66909b53c2e21183f49e130ddc6b04f07807e01d2782c063059102fe05180be9e0705bc0474f0180a205ac09f8eff811e34fc0424efd87ae194c203847c9df7153c6abc0811aad3be61d58045080a035406d80e705ba045277bc04b00cd3bd677180849de703ec0334dd79bae39ba778c0850dca1b42765c5e71d95084e01f82129ddf05c40494eed81a617cc06a4eeb830e37da774c09b0f5637da773c4d108f53b9628783949dc7375c1c14ee18aa615442e94edf8146050c6f440c1805602840f3829701813b761cc82390a16163a76dc2310a9637cc36a87489db308c46f94ed78eba174c2a983d09dab152c35c4ed38a961c5a768c7170ec93b3e1ba83d507a13b3629085cd084d3b2e16f84709d9302ac1fa40dd87321b6c6a240d781ba006c06b422b8a9a08aa763cdf31bea373a762c17b013d3b0e1ea84ef0a020e343ae847d0ad20f42760c4450ba50a0e6d78253013606140c087ab040e0d8c1414ebb9d7635526f2c1431bc93afe75c80849d7b37d40424ebb9bea37ca75cc6cf0d3a019a756c6cb1a7a3ab274dc0411d35192632485d28f2b1b4c36586bd1a7a1e5275bcead1d6b1b6436680889d671b2c0454eb1867218a433e4eaf89ba1482756c23d1a893aae1248d9e9d53026402d82c88ddf0fa421343bd8dde0ef2753c2ed0b4a168c6b94ea58866049a715c03f0b32083413f8e3b050a093469d8e2a9d4710bc2304d3b821a34ea750c42501ed3a7e36a80849d3b1cd43614213842601ca74dc3ab00b201d274cc66909550516051814502453a5e07680f100593a5669e808e8dbb1bbc36e808e9d27104423e4e918c62158a747c6350ac93a3628a839e9d1734dc04a4e8980b200b2743c3cb1b553a1631a85609c8f391c1c14e839c7201ca740c7090e9139fe10782849cfb008471c82a3071a036273dc1531cb539e60ec802c9cef10042e94e75829e00dc0454d7d82a635f2739c4f30a0e174a738c4431b5539be1fc83849cdb19a43594e6b820a0812725c0431c9539a63b385789ccf010402c83ab00ed398669c84331cc2048a732c42f0d71398e69c8433024e398600886b89cbf143c1cc4e5d807e08340394e5b815204ca71ec3511c79396601880849caf094c6bb4e55840e0a0a729c3a90fcd394621a87869c9f012c0474e2b9c7a01ca6ffc2371be5377e0808109059136be129809c9b3f012c0484d7f80be027a6bec0a901a935ae0438d5d80020242473c1711bd21fa6004808e8f4700ac069479d899a37fa3cdc51507451e6602f8812840b081410a82c88f2f017c04c47958122002c114478d80a635aa3c5c0e91afd1e262e08e2a8f0f00dc6ef476b86da357214dc5d905351d8e01e87e88e87050c6cf46078be635f2288c5f90a210e161b6838486ff0db41bf438386da0e0a20cc5fb083117d62fa8606883717ec20d46638bee198a330c5f70cc10e561b7839487330dbc1cc4299850e0a621cbc36f072d1ca60a988e68e3b1ca438e471f8f2a1d0a384c71f0e111bc638f86f08dbf1c7c36f47178f321c5a3adc76b0eb51bce3b586f2814b1e7405247478f3a1e6a37ac7a30de91ce63c687388d731e5c35c40158f2e00523a2c7970ec516d63c585b48e871e1c2da47418f1216d21dec74507791cfe3a183bc8e2f1d041de46e18e8e0ef235cc73f07790aae38b82aa814b1b8405240158d7200526d3c08100fe066233cc3f10cf136561748da69b1318046d74d81810236526b8c5ff1ae135ce2fe8d729af317f46c44d758bfa3602694c6011ae914963008524826b020409a4131810204c209bc081026d04e60408138874f0ddc1d3439f86ee0e7a04fc07f013d19d62ff867485f7))) (q (q (ReplayFast.packedGroup 6 0x461528010844f08c457b41218286051c5cb402980522bac0b68b26805305c40b58c30802302040088b4517ce00dc0148e30817b19642b94029806e0b74040813b0292053c5dc8bf3005212d40e584d10d8e02045fd823517ee0a9c32c808388e236b2014c081079a0f1423d85ed0cb219445fb8bfb08e208d4304880080230a5c07c8ef105ba02f4008813b027e051c5a98b9700521b4c36586bd1a7a020c5b1835d0242023c0258a4d012608e471f412182d205c45cc84cd03a1020e118823d20e2024c005811b044d00a60a38b97027e2d4c0418b63046208f482e8d6b000e00e436c8b73023e00a2041c13b079e0f141ae8083010e08d45ce82a709f2196430983170ae61c4c2d286111741020e04187b680230a5c07c80bd00223f640448b73046a00a62828b9c80230a5c07c8ef1017a0b743658d3d0052378c0048011011e024409086b904461eda7f9c2310f6d1e2e25a83e080531b2c4738b990da21bf407c8029004e00640888b5301d61e2c0b58ff29bc70a5c07c80bd0d96378c5ce82350f6d378e14b80f91de202f43db88e7173234e469e8de3172e10cc093822504421ae484fc00d0121378e1e683c5099a058c6f14ef1810201fc5688adf017b00dc05181431de202f284ec23501153ade1188eb68f9b1f343e4802ca137008404c50998bca2372130c1f504c137a63368189095d02560b88de91a6e025284bc2e7059142560a68088a12700fc14f821103cd3ec67d883de85a709bc1698270a1231f945bd453f80ea14fc039508f809607f484046578cae174a846c4c320d5422e02f802c8d471a8c0ea4dd5807e37522bec05f0ea615f43b383bb0aed42260288e5ea10f094c7e446c38d86019a73dc0a91cf611146c08eed9dda102c06a4f7181363dc2842c02311b60e8a2bdc68b0af5420e02c83a28a3f137428f406980960f7c1558068a1030f7c1558dcea0ff0f7c1558e208df305ac0dc86f91a7a024a0bcc0ad02f204ca83ec2a503cd41ee0ac8748a0f3057c1b0831aa0ef080c0ec81e6a0eb029c08180d8a0e7051c0915071847a0242837c20d050940fe2a5903ea0db140c27885d2a0d71a947f0457d8ea61d2c3b38745093212540b48417013e0e9c11c850b0af941a60df8796a0cf12dc1f0506586c20d742d740d185ba0344089506383b2392a830c03520bf3d743a6505d8462021a7d0cfa107053b760288d3d0e6a3b74048505b886605040915059806a0e127ffc7351a7a01447f5808f082e3ffa82bc04d07314156318855ca0a708dc0434e4d82763932828c09903a6016c02e8354a09f03cc213452d8a5a34a23f0c3a101d61f8274fc14d0ec3118c74f8760a09b110c20f904b81620fd2824c1870f2d411e1ab820b050941160a68d679ace022220cc0e3083117d616885f49f2f00c47cb4f0580c23c12821c0371c6141060c88138a07f197c2bb503d81ce12b27cbc04b1f2e019a81dc02b003a03623a8c75107b940e63528084a06f0ddc1e85035827e3f62819c05f074140c60b88e4ea05f059406b502585220a3c812502d82c60c5a0d0c0e70341039607480e5005940ae0b08405008a036a814c78307b91b5e02586d70121409e0b1865108f140960b183610ca20c52811c74b07bd239e69c8d3d11cd4086366901f8e9a0f7a80ec5971f75406e274875c9deb00e477a501981de00b280bc51b074d40561e590138c0217fc2ca479f81da00b231dc6171f8e18ec3a387a4812b014404a46bf8d7e1e7a35dc0390d760e12808c6010bfe1632807c04b00d1403603083a2a017010c0695009814e034a803ce3900f140162a286b89d2b012c74a86ca9b8719a46e1449b82d2105c24d5003832237da800c2370ac13ffe0b484ac9ffb053c7f08d679ace11827fdc7750e9a1cb47374ff980b20e8223fc42f0e2d11e623c83c108fd3fde19d825a9feb04fc11b80889fe712d40db4ff180723e623c0c6d50f012096412808a9fdf0d741404fed82ae36027f5c051072d3fa602083ab0f19051621981448ebf1d7c2304fe782f637da7f2c10b1c913f8e2a4822c9fc300dc0a780849fbf01341cb4fdd8f060e127edc1471fb300e40424fd783ce14dc3734fd58cf619d415785b908e13f4e2c28fd183ea14827e7c44302691886016882903de0b2230fc61f0c420f427e6c2eb02293f2e12b8185013935d61d680590f351a561ba83d307a1178635a86b30bc235d230ec61d0d2a196a7e4c05f1aed3f1e30b86609f8b1a147e1c323068d3f0619083469f7f16dc2e184108f27175c34487930be903f606f80bb01f93e863978fa09f7b0f7c7c380909f77153c2b94fb98c3a0d227dbc43707a13ed672f800101093ece2cc858e9f0b0dbc7c24fb19f0e35127d7c04d1f5b397c7d5cf7f07bd3ea60a68e2f0ee93e9e19f867c9f4b130c1ed4f479e8e396a7d1c04d006a1b143a6806707ba06c477a42838b3a0a0a3c9c79306893bce2658e98806700cc7794e77881239da7d0c74f07bd3e7e7cd8f9d8bbe1dd27cdc0311f3305340424f9785560f72361ce950d853d4638286cd0a9208d438b8087085a00147a88136823f1c143668549046a1c5c0448087023e00141164f9582a605fc72d4f93830e02627c8c18703a13e3e2e685589f1b154c2a8840307fa174a7c5cd3f1d553e261b482849f0f1b7c3aa4f859cbe151439f42ab8d92) (ReplayFast.packedGroup 6 0x143818f54a27f08fc437513d8e0a3d4a89dc07504260ec289cc0ad005944de2628c6ca26b00ec7d051338a1e440a898c03d0206029c06a512f8422080c164512d880e174a09bc159026d44ae07382c8a253143c49151278206029c07b4d318ece440a3c8c7911a61449635391189ecb12fc40b4763875a1d8c7b283a2a2470cd412d51038a96440a885c03f0422442a890c02b03cd447e152902ea23b095c6bf509b8322426c09c511b8cf200b288cc2331a9111862198460a22f08e47e45115854a0c4a230c14108c1444e07380ad1b01444612b8195013d443e1a184c1037144363ba8e610e95442e15181e6a21302a40ac900aa20f10f409a5105854a04427a4cf4907a13fde3cb8ff71f91440e11f85789e430bbc18c4bbb887a3c8259dc07f00a600fc41447438e862cec0a4814f17752cee3a18b3b168d1c760f2871ca20301fc1bb805f0f2e3f241e88d29094a0e9a0c9c05b032543fe04f8021027143f62ff8603030e12ca87dc2a502be43e61ae831aa1ef0f041e58572a1eb01743bf50cf80be1e5c0c0877e9c5b1804301805f074d1d7e1fc875f1cdd310e1f4840a987b093c0c2809e94cb10cc2178a64842f0d8c10b82848b97041c71640f184a6433c7e5854f0b32164407882810b960da41a44a7980723de23c6ca79098629ca2e2c4b70986310a10acc3d029e2d62037c06f1f92093c125879706ee014c03f803d218a38b4414810b1e7e432c102c601074d01be7e4824f0f2e17d40298219042a081403783a3074217140798d2e840b085410c8fc9049e092c3cb83770bea014c03f88290f1a432c1d3860111b60812879c053007a43c61d880769daf0f5c76b50ef829a3a8a76ac42f1da943b60268e5e97d710cc2178beaa1d7014c7af4125886a05b409250e9851e0a4418c50e7852a0a4409b50e581da039c80550e3897e132468c50e18132062c3bf50df8322026286ec21100e5436e2f78410a17302a40ac804321713b062238ec0a1b3014c70550d580723b8c86a50d787ee08c435d50d580724172869c5df20b93e767ce8ff0a1a30ee41d150cf830e027216fc2df07c53aa6189815505f53a863d58ea881e3094c2a78ea11cae09fc140809d01e20b841a58d2ea19b059c18850cb8c0603cc16450c9862604ac18d50c78c9e3ee23cfc3d70cb2058c5e5420580a601fc102806f0f3d43160818e2ca187197c4554e4d80723e823c5c78b1c9942ee778874a8f070e0c3c190669df3039c0884eed81de3bb2393c6850e4d39ee0a98e7a8f270b5c3c946dd82821b72718cef90fcd10762ec841c88db37147184347828e11b2167c68f068d03f616780fc9bd3133c6f44fe5807a3f92750c2531f650a6e0308ea0850f0a1c14d44e789ce42ea83ac03d20e941de01f907685ab0c9c16a502789a2409a7e6c0eb1f9939c60bf8e708cf3180c33c4d958bc63652144c289051622c62a5822c915f197c443c8af110e1a3c45840bd87ae02f2860c35d0509350e01f8d42a17f10f40ab847aa17b19647a74497885e125a85dc62b0ab1374e6e98498a15b010c8564eed81d6108c77650b9854a036a85bc03d020e35f285ac28d05123a923acc7590b1942ce26e85310b9d42c621b90af899a11da83ec04320f9375e01c8dd71fc142b61528e791bbe402a726c37f1c9a3f62855c36d070137ee0ad8dfa9e9f10f40ae847c8297052c7a750a982aa0bcc0be81309cd742a403a8e6b00ed42a602b80551a76081403d50a782fe110c852c1550265382e01e8e0aa147115435c50a1820e39726a3c03f1a8d41ce6fb8ff71c113fce11b8fc58eea177c84a4d4f80820ebc6a74e37807a38da7b4c74b1a7a1d34382823d1ed241c27cac2391b3d0316062802c9f1703bc1d34f3780963c0a78cc2370ed5383e1bc8e0e827b04f478c40bf827a02fa70cc5e50c19119e1ba83fd08ce3862446c50f111937d60188d551bea414a778c36f1cc93ae62218f948ea311846b287509d2b01041d583908e0312fc1ee45f580a6395a20ec0e10bea1c0420e4e7f815204c273cc37700c639e2209c38f0a120f5c2094e3f81d60442718c67b0c0a0ccc18b47278c2e1c9c7e244a3879e01fc251825c9bc70cd412c434785ae175430c83470e4f1c9c31c469f8d3e0b943f74de19bc2039c08a4db5810201fc56a814315c535ae0b1830e9a6317642fa4b998c320bc23e3c33d0cf5198e30b86628f5b0cd417d400f828e003a3a3ce951cb117ce2d38e7e8bdb3e1c777446d886641cc6ee8088868b0fdc1c2430f8ca211ea16fcf370e990b5630d8662854f05bc5fa40cb8b323eea041c5e705be184a008c7b7046208d406587af0022020c3d641219f163962041c29f054a0c3c1848303054e1f543e087bf0c320b5418f8083068a1c8c3a3863d0c72112c2ea85db0fa61f1c30984ff0819020e33f808281970204065812117e6053c1528b448243032c152812081970a942f685f300220204698846d06160d747f980ca88db0204698813b00fe07540e6846d099a13446d984711732050c6d68bfa973336b45d045ed827600441e683c50102006401280d508fa17b41858b991a6334c409f814316a534c65a2814917712e6609d83c5079a11f423b802500320354040807f039a13342688d311b6611c45cc81431b6a2fea5cccdb5174120062d2864f0ae518260258eb9010d)) (q (ReplayFast.packedGroup 6 0x3be2242c6d30d961b343b384850d714896039922504f5491e11492458016397a921cf7900023eb2920cb770fca30523c0c08b0f0215e291fc701192948f63b88f3aa47700fc8f952338dda1d9424c510189f23c9c1d88fc90496093c8804bfd829a2ff289dc31b2192059a270c4e11e4e0df489d84e106ba48cc3b5821904f6092c50f8053187a3cb401f91f31a7507360bd81cca4671384793837d09f244ea8e2ced50e9501b603691c4a18b0da426881d489c31dac704824b049e48cc796803f041a1384081810b23e6287c16444e1a4663c9c1be84e124661dac6718f27218a3cb4919876b2476064c0888539208d48ee5ce87e50d9a342491cc74d0e01431691992229e8343147a05235827e05245a4510189f2083401f91f31e5a0ec48809234a46f00e47ae52339e4e0df410692332202083401f8e091e5a3c9c27c91f3049e092c1be9236a203064c27c8f2d0bea0ec408890470ace15b48805237876248d6716879701ce066c164829f208e0b8c2b590c8a46713e487952318aee123c772522f8292410a916c659235948ae24f84268caf191c32b50e3898a438a914c4c719d1489e0a68b8a9b4b17046d2522581ce0b8c0884a5982be0a94188492394b2053409f8a6291bf2494491852b11bd0d9609d8149029a04fc5258aa114be0a9432c8dfb06ca442241bc3b9106d488e3b58c34a4430ac4089521f84160804164505b82fa0bcc8c747e982d61fa482d521d94ea053455c521b85fe04e290ac335205947f690a91fca433058c1ae865906360784860521785860ac4088521589f24832310c62103e60b22903c2b1240d484e1eb90f7240611ea908d06107b9483e0b58092a41b3934905c76b19c548263b58b9c817302e41c24ccb8992332a903c2af04c536a616c804b1b3e023c0f48da89dc700e47718df2a15f10dc0b090ae831b06341645205879611f22f4c54b0bd136a606f83291b51480e09d8ef486cb0d9418d4bfd827e2ff2900c0a902a6034a8ffcc3f028e2efa8fece4d19c10c1618280daa0bf00e482f51fb875a0e828e1c107007a01ec8e18072a05311641ee46c38ca20c6a0d8d029070506a60d481b10d8547e622786b894e7170c2054a5994b229ca787c03d00ee3c3c03d51f7866616428c0c24d230147d60a4808aa37b056472d45418c0217f42a045e9807246f2284c35f050913861d88f2d0f2e3f24073824f0222424c14f835709c214242dc85e921920bec18950f380de43ca8f9c28f0526079a8c0c25105913c861528f208fdf1fbc23885e508f9363614791808c13021c366874d0d9634f43048e4f035a0f720edc043054a41f401581db1b1a036a8f8c1491de9455e1779156a3df169c8f551ed813e012475e8b828e130a8c38451eb86be09f20d2c74d0e961d3c3668d3d0d3a396472781a51ded47a636691ae8be70d7c2f951e7841a00fc87841cd82aa07328b2c7970302459289dd13b076204148b251e5846a3de28f1c24b23c30d7413d51df897a0f6a8eeca4d1d722982806c5151d1a40342c68759084e17241a4514b8c6a452a8edc6d51be547660b48fce81871cc437280c28acb159436951d79aca11921dec435077a3b7a8eac5e90cb5474e7828425074d1b0e02586c2a3a317fc2c951cf80b201ca22fc42f08bd2b3e56e8143159d456e152915a803b00ac00e80daa39b0f7c7c38092a2b7456c83e51cb8c6a337234fc1d50d3e11e28e4c0591a8d471e2fe85ff0d6947164148d3aa38701641d851c1846a37ca8dfc6d5235d46d61dc888e8f3733741fc8b88840f169c28a879b201a46d410351bd84921e563ca80868f37169c3cd51bb9d8204e27eecfdd07bd46e61588262a36f34ec741476b846a1daa3cdc5150f36150480680630c160b248dac2510cd6164a8d9c6bb23630fdc81351af846a021a714c14d1c51443e09f816d221d38a631a8e288bef17dc2fc8576a35b10f40ae847aa2130a9488451ab9c5a27aa8d4c1430109469e8d18c67046a468c53c8c568183006c06051a58da61a9c79d4eb382863cd4759516580a6437401f8eeb06ee38b459d9164a347464c8d0cf1919c5467e4f489e71dd3014c86e8ee8a33b08c47bc519b8072466611b8f78a32f056c3a451958ca213628c9c23114f146460eb8228a31f055c883518d86c205540e7514f814e453a8c4d189171d462e0a786351049462665d8c291f022a92698cd310da5461e1bd81db00592d0e0a4813f171a06445a15185887a04e2242c74d090a15da8c1c29f05d9460616d82c8a2ff047c3a6517d827e050c5ad517b80be0e8c8bccfc903ea3fda8bbc0ab081545d626684371c2545ce0c3809ea2e315142bc516f9b0e0bea258c6030bfe12c28b6c54b0dc145ae1d187970a3206140c09169843634ec03d516782f63fb2242c48507b5459603f83771f921e5c0c287ab0c4207d48b1c679074d44ee02990dd007e44ec03983771c5a1e5c1018b3b0f55437601f810d21b9458629783a6a2bf03ec5c4403380662e228aec1910959456e015900aa2b3151438b515780163f8a8aac3330cf5454e25b83db08fe1d325b3ced516cd454628e83a6a29f02a40cd4d858cf2036c06a82dd1b0940062a490009ed710dc7b5514d8a2a0e9a8a5c5450ac145262658474a28f19bc317514583d63fda8a1c43320093d2e15f8f4a8acb1a9c2b251418ede) (ReplayFast.packedGroup 6 0x2a421b2c06d1f3a1dac27c8ab8850f0e4c0368287076a0d9453785750a3e39344468a8e850f00cc537836509f20a1a27ac4f520350a1e143806d1c9a2a42143c39300da0a941d982350a5223dc4768537050e23e21e4c71101110d965378033072615d40368a8707920ed4552876b0a1e2a9c28f816506ca22f21e4c06d12aa255c03f876b07922a9a537c0331c4229bc7cf8faf1e523a746804f2989fe29be7108a6f1e523ebc64b4f2994de388427c8f2697af04fc5eb4f278062479464c4cb38086083c1528cb29e470e4c7ab4e9d872601b47ab4e2194de00cc71084f90a0a322c87687370e7a1b343648f9b182e05946434e2194de00cc0368e211d3a323467684ff1f3633e4365873521d93a76018854b06de46bc36587350d7243b474e84ff19c13a766438ed50866322483d8bd29c4300c41c98e21235e2f046464e2182ca1b3c6a7c69d182d32ce06d802b20f9305e01882a500860134710806703f603e43d1c7a320f92f063f38bbd89fe0eda537ca6f1f461cb46b44b5d806a3e82537d20b09f200d41c1872b0e6a43b4670477b9516450c52d40338ef601b40198a6f149605245ae8ef5150d2d760368a4b029214143928aa680672d743bd839300da00cc8c490ed246e1cda019c04d16ba1dec5e08bbd171e43b439e86c900652f066078c2921da1cdc0da850509ce30aa5dece9d19c12ed67a08c0e96bb1dec2fa8b5d006201343bd8bb509f22e4411a80870d9e1a740194bb59f022d763bd8c2295c3110c8ae477b9c9a1dec5708b5296b313148354b5380da48bc5264ae19f023ebc5cd80311f0213e48f28b9c8ef71dec5708b438062479461a4ae19f5e13e42828c1694470f5c91649d99f4a1dc48a549cb886e45223c0c16d027a10d4919477f8c623d3a3bdc06d14e11ce63ba8aaa8dc305b472846c38ece40fa2fac06d153d13a615583de879319640b283d70b4602f487b84e909ea0f2423e83ff1dad06ee2218191026501be0268f8480db17d40378a2300da01bc79385f50d860eac664406d837601b4370806f0bea13862828d12837701bc27085f513b23ca403785f509c201b43709101196501b603784e10bea01b44ec81ba8dc31b0c03f8053249a1b8403785f50e72437c79f877b16ba46445e0477b86de407c366811f0fca2d2a39cc6c30dc20dbc03785f5186e1ce479983df0e9a047c5fc47399a161c043a686cd0fca2e7a370c06f0bea3392361d24f00df1b840378505143e01bc3618a008dc3272c037c06f0dc201b67968053187a0834793807f06ea478c03646e180de13844e481bb9e5a041402990dd0efd01be79381bb0dc20eac60f8f270dc201fc029924d075606ec037820d1e5a0f7c791874d0d9a1f945c146e189c23044037820d09c21b0c37090f307be1d34366910121211b862708b428d870f7c3a681b509cf08d479d44858a0a30d20ddc07f00a606ec926820d1e5a3c8c03784850376014c6a7854b09ce141468744e7841a00fc029850f07be1d4c3b3857904724892242c1bb00fe014c926820d1e5a3c8c5da806f0a8a06ec03f8053249a353c2428235186243ac704823909ce2d6428785790ef21dec3828739248a3d4a273c053013205a470482391e5a0b7417190df046a15142ad8d4f06de17d4046807f006e1b0c28792470dc21e0473a909d085a2b8409d86952126139c18846c3a3222ef2242c5450ab60dbc79685f5046a30cc28791c5090a2d4c01b8eb3213a2ee409d91130222411c17182dd0d8616a25dac1bb00fe014c9268d4f00de08347968bb51e473cfc0818f331e46027c0cd833104f52ed61ef874d0d9a1f9411a9243173506ee106803f23e606ec1c98f2709c20ec45a1c4f9193106ee1b784e100a606ec5a18c1521be3cfc5da8b4f2323050c3924b4380de138402983df0e9a1b343f28b431e7e08d408f808917b204ec89ec0a91ea12d0e366924121be047c59f41bb80de13846088f2d01f208342708053097e1c043aa86ff16863c8c04f816903760d0413d4b438e021d3436687e516e501be7938b4300de0eac65a406f968613844e28c77181e01bc924910102921c946464b43a462014c03f9251249a2d0c613854b21be43ac79f8e09176e2d4411c8143006e46447a0c50518552d0e91892511686152c929850f1e4e01fc029924d1a9e0dbc2fa8cdf21be43ac7049047047214141c4838d0b521b845f7842d086633b43289148968748c4928925300fe014c926823516863cfc66f4f23841a3d025a1c5450a1e01fc029924d1e462e348758e09013208e45a191910af2001489e87789e4747d47919246a4a701fc029924d1a9e30a4679854b21d63cfc7048099171e2d0c11c80372322141467c5191846a427436986bd2322424a918cc2324a248c411a850519c548c603f805324a249349298f2924613cce796810b020601fc029924d06ea00fc79952318a96143c1b78b8923ea1b4c36587670e6a48c435c5225a44a027a929d25100a6353c670525189c232128fac03723e9272e27089caa49f13842fa8c9aa49b0dd40208828a49704fc04292398d9a48e279fc19321d60abc79f51c5a38a308a7a0c24b049e3d028e2c36f185e4714833524996e23fa45c0478782862f9a3b4c313062219640b346f18de21da23c0c78702860eec3c052478a961b4c36586bd0e6a491a77cc0730562)))) (q (q (ReplayFast.packedGroup 6 0x1b343a686cb1a7a04b44a1854f1d9e285c6eb89c89287250c148828f12e2131470381b912ee0d0432783128f1726f409289b10bea0a4414a899d087a04e40b4878b0fca1b2c69e896f1287024c1248a208f170a54148843d027205a423f813b0102153c4a886951dea25ac4e0878b0fc917d614885f512862eec4ce49438aba25ea3c5cf630d9517d654d878b0bea0a1c4a145f5942e1dd40a6874d0e961b3469e80850002023c28285f48f173e74143895a8beb0a4414a816902d605bc4c985f513a11d961488295133e17d45124287841a48ea092c9b1137a04941ba807f05260a54143805f14dd0a1e036895906ea01fc1438045105201241c0c045051e0a540188f9f0702036406d80f902763afa1c0c405142d0a1e4f38a5d1f02262a092c125139247c44c541b78cb243a2092c125137a27241488765177606dc036828712be27b44b289a0850f01b43b589a507ae0db421b82870f16265c09f8e5907021b341fb874d07c60f5c25a84c908ea19344fb478b9f461b3439690610f150a1e1438b538b32153c05e49a593e225844d28965827e3c7c7d1495187ae3c223b2c9c91f3a285a0dbc07f05260a541bb805f1d3904964de81b7056e0aec240819b00fe0a4c14a899d129a0494143924b06ee017c017802c824b04fc21a816d097e01b41298d7f12a20dbc4b28b530b22197424c87650d9a1bb438b8089044a04925a9c36f0a86153c79a89610d9632ca4b2c59907c245fc4b0494d827e48e472c428780da25941438950836f26f40db8a1720ce1d34366806d16a62ed44b08ff10a0a25325dac6cd085e3d6400391ae96a726f40db8a9b9f3e285a54cc2530a9e3eca52ec06d12b106de0368291052a2eec21e847f027205a44c5813b097e00dc04286d10dfa06dc07d8958911b00dc81c477185260a541bb8e888e23110c84d46c180a649322fac443027115760ae847e89db0454069447f887a439a100c0330d8217d4100847f00da13b4388855d153205343ba874d0e9641ec3668a5d1ad202122aec43707be1dc42ae471189da01b47cf8bc1198513b603687111f3e1dac63d919717a204fc719447f840217d436080330a8a01b4276895112a62a6c380874d0d9a06d44468b53153205346a7847e96a7141c279875d0ab9223603684ed0e231dac54244ed80da3e7c01884ed17822d4c66644ed8ed600c45a98c7c8403223427685f50d8215d4388837700fe017c022882904011c460368737176a41ec3b58a5b0e222a2a5dac06d232e1dac1ef8a5b0e9a04fc546c6cd1965223627686c1111a17d23bdc05f06ee01fc3bd488d80da22345db8d010e9a1b345468bb5124632ca5dac57500da34043a686cd008a017c1bb807f015200b446d83a7176a32ce11a8088976f22340368031151a3d945db4bb5827601140368d850802297a546c575196522362ba806d0086017c1bb807f07721dee819908522351c462a2871102824432276c4ff0bea13b43604739801a4012276c06d111a2a3427687390e9a1d2c366907b235e2ed4003877a89db2a34036919707be1d343668bb5129a13b25dacfd9027e2982546cf9f0ed6324c83d876b07be1d343668e59027e264c276488d9e463cb43a5806d176a001c01c9005151a10d44468a5a976b2ed4796c06d1a013c8e3b58031176a48fa748ce9108e917d679185f49e531b2c7f8420180be080483e908511b60e9c100907d054a38b41bb806d00fe109420f8e7308820e341c4903b0c3e0f4408a862b06ae4452100c05f1c5a08041058f289cbf10141e98165086e3c7434a847d09be195a659c04500be0ddc03f840502ca36141d388db1cbd04de05482f7026d13b60b2805f1c5a0a9465984ed07fe195c18d83571ebd223688490b91b262232794cf2b01313c8e01884e789ce46fc3bb466d8d6e1acc305866d05913a76021802c9cbf3abc694802d057a453c6bf4e2187ee42e2614c3b707212d4e5da87008d831b046148b529ad3001c8a147578eae1a526a7c007010934063808aac98531cdc3604bb787c22ed68f4874c8eaf109c2e48f8e8d832b0c5c443fb8d821d5c1fd4ac382921c9245ec8bd19bd1bbe377847c951f138c2904a6f808e00b252fc42701e61e5a4abc4d50d6525562f885d291f333c425d8cf6917b12ec66e488d80be4584819471182d21e5a019c06d050e29c40198711117a2234476c3df1c661d3c09d8d4e911b0df4143803300da30a45da839300de22345e08c24917b13fc388488d885e10cc613907b176d1c461438711111a3ebc619488d8e220a1c44688bd11da13e460c48ed89f20dbc61f8d690a96484439586b9089e3bd245ec88d050e00cc018816509f2305c7238c18911b1c4439bc2351ef51c461438c0f00621c4461490ed1eba1cda388c287181e1dac27c8c2a86cb450c3a54287850e29bc019806d06ca13fc3888f23111a0f7c3a6874b0d9a1cd472f8001010a141490e488d8a0a2b0a388c36f07be1d3436681b522b210b42ae82352486425455b455d8a8a10141e9855d0c62059423e436594de17d2143c365050e29bc03687111c9a2a3c54583df029a1d343a586cd0e6a3ed2388c39300da0d941da828714de00cc1b7857515422a1c552814d0072143c28f854b117a056452f84330d721cac1c14365850e29bc2fa806d06ca2a2c0a687750e9a1b34044823509f2) (q (ReplayFast.packedGroup 6 0x239e09f88e70d9640d269bcedf1a6e40c2378c1450de2125a6d8d23d07c1366670b895a8c7f028c01d81431b320dfa31ec257013d16ce31e85b30c7d14be2978eae8e033c0c7c3870093270f4c4c94d9180820eac02c807892231a2448849a187ae26826c7c1a31ec9171626285c4863f38b486742cf863e0b3a6bec36f1da514de17285369ad302a47a34d5f887e3c726a7c5f51fd1350e0c491749a0301548934a0f81de3c92235c1a9141d119e235846699ff057c856473f86ea3b0a39dc54b0e7e43b2361d0ed0a1e1b0c39d4ccd8c4a0f425e8c0a91e8e16fa5dbc17b0f2d2ed62f7840e974b10f402284051bf6363c0e18d7c81bb014433485910b1a08e428580dc953734f435c800d1e0529ce04d8fcb1d411d8e02c876294df0dbc8024a5d828e05ac73086cb1f32000400186dc945b00048384a2980b2350a3f4c74d0fd21d2a512c5a50c9a43dc4d042ab87be0aac77b42078752081a304c0310c1128863ac8258943716343ac88e4942f17342dd840e8a5b161429649f7884e0e82030c061015a0e840798d8093e31b6c7f549ed8a1e45c24f3cdd71739277e5e18c4d02e22bc24ead1250da5274600d802100ed068619d81a0939b256412d49c9846a32624a0c8871b222724344894093931a0448b49418d1e25024e0c683121d24463408687122123fe6248c6307f22d8a477c8ef11fe1a14480479386461e4a4d9cda91ded26c62c481f5151d04de2238136935b00dc6f28ddd235126a60548e30934b05246d887e4860b0c147a749a18c9a3b9a4cfc5950b1e19a42d8499d8886020481b47e98dda34f43f4499780b20e8c8598076931b00e41b684331319264e20290ae931b1ae436589428e23437c0c8871100ba448c04e498b832212ba4bdc4cf1cd91ee63dc86b892ef387c4ad49738c9e40724b8c237212a1b4c36886a71aca3a141dd8e2892d7051c72c48d180a6027a272c1f109ca148a182c16501520c145dd46a9807a39ac0838e7d214114de35485370c1d174629b8d728b7f10340548fe5010216dc2df8d87007e38e42e881030592076401685ef1c1d1746884840c8b6f16dc53945bf8ba216fc20548cd91a2233434388c481d3039c074809892d325a468384b719cd2216340888492d312e425e8cdc92cb343466f84c319fd2586161922092bf10dc6ed495b86ea0f4c7db49599aee0cec04c4215842a05340a48ba4928f0f5c326901c9287051c042485f87e203bc05948478bca11c2422c231212920967d590568f170eac8e447039b3620943b780050e063f8a3b4c11f0db2152411a91af011200140008007011e046c08e8e811fc50f1e0d4876b07be1d343a586cd0ed2047c01783c703520a3c14a8993205608d47b7897a8ed306d436681a9052a1da43c587b38d9a08d48d78089000e04ec7a8478b8352267c11a8549235e02242b0800721451da60d4811f8d9a46bc003811e8ecb017c1d141238dda048a0d4c1a91c9a27223a3c5bf0ba20a3c14a840b01b51be61ef874d1ef21c14360c0051aa517a601e8d5e89db08c42f4447f80fe0a4c14a837721150f1e0ab847e8703153c1eb8fb6844301b48d341a98a0a286a08cc291051e19640b18318805f046413281a9044201fc8d3802f13aa0dd41c0804710510e060d4802f0442046413291a713aa17d44b089b30092017c4f88f8107022632017d021044200bc08c82650352469c2fa8b3b078e26b411b80891fea04ec8738992805f046411b82ad05760a3c14a83df0e9a1b340448f6f1be6021c09d8947005e13b22fac07f0d8108864b78119047a0464118811904ca0ae415b825910bd06a6110811904ca0adc156836b03521b343a689b105220a3c2fa86590625088632786f905220a3c1898341144206a4369870d0232088411f82708df31be42cb822110cd1be611089b10232099415b82ad05220a3c1b586f90cb2157418a813b01121b2c69e874713521d944bb823d241d1d9637c89b10442046413282b7055a0dac148828f0cb20c5409d80890d9a1d343808747145a10dc2a7807f1d9e38d44ef474784420224366874d1c0e26c237cc9b103521b343a686f90eea28a237cc6cd0e9a381a2fac3e10eea132451441a9844204641328089027606a2110c231023106a615b82ad05220a3c18883190c9e0daa096cf6907bd049611e8fb0823326f409289b1025a25bc0d48221027e02242fa816b0d9634f40478049056e0aec08c8197007e1ecc3d888288beb08840b5813f0e8e25620d4c1a5046a0a1c4b041a58062069481083dd03523962110c99d050e250c09d85f50d961b3469e874d12b2012c3a38f0302d208843ba87648beb04ec3f28e5902b2251a110c291052a4612096c9b1024a26f4096896f050e08820dbc165036d088609f816b0e8e17d415b82bb0232065c148828f106a211c0b28769108a0d041af822112d2132437c45f592de17d4000800300721b7428289cc8beb04fc04286cb1a7a34e43f48a16825b26f44d881250bea1e2c096899d0fca1b343a6816905220a5409c844312b625c4833897292b705bc5ac8a24825b17d4096899d12870adc15d8291052a04c473490e6825b1f94366874d016a0ae415b8291052a059c09681390782110c4a1826312b6169487183e092b743dc1868280928716647dd864f21c6135c46a412d810205243f286d10dfa) (ReplayFast.packedGroup 6 0x1ae1c6860703be07941f680e50e3a01ac06841f58b1a07d42c84e098a921b4c36586bd1d021ae21bdc4e50a460dec016496981ce25a247ace0903d641ca478c8f111e917b62f690669e1f193c1529078834306840e8489d8cb2227277ec9e31ce5274621d861f08f9227605e89d11139268649889330d1e2432187c4d1061d13d627a89a09d8f08d470e4e93806e467271dc3d31d2a0ff42018059075601041e6843b073e1dc47b685d297f31a9482944fb86c225ea275c3d300820ebc1c884eb09f60ff43ae865708f522be3bc8e428f0f22bc3c34bf587fa24e63ae8f48873f180c300839e915f257c49c814902862ee401b813b1c7622bc8f28bf6915f3de44578231179122be1e9879f17ea19641ae8a25019643e45fd8bf908da1b9c4574e3b89fe24e270ec54913552fce21c843b1c8924ee82f91de9273050c1ef874d246e2f52489c93912761a3c4894b978b9216e43168e92968b1d741fe8e170d29257e0a1814f17e5241e5cb81471689241615982af033d240e1c68d968ad315a42b883d091e70abc15981bf0256066a478c90311e61a0447849038d121a1448148f5920e23d434789048def196444e4305808a0f4c2028304894b10dc265895f08e90c9615e82af04390bc6252904e82ef0c9417881770dee1c6a707c331033d372e17d83149ad710dc6b54d8d888604ca3a8c4b7085e1d4202bc59d043238ec02b4d358a8a08d41248795000a000469a8f528ac708d42b14d31846e3cec3b787771a7a1b546ac800120a530be1ef874d0d9a2112109c1070425303625b906a981740847f041ab8a9e06aa5fec54f0b3239f23d9c0a90f652f5e0208996977f07f4034412382461b625a7c3f1074d278e05589e293fb107c1d349e38086059415283ff01b527461e58efd1e5d11ce4ac819a80c7018c28e83a288df34c482e429781ca044201dc1e701f20a5c01d446988de11a42398e1c88cf100c23346c184621b0482e434f87aa357c1a747a9877240ca374c3b71115175e2a784d509b606ae2cb8e10834f069c7e040fd85ae175c0d580fd0dd2372a3adc2e50c1d198e19988e488370cec89544198bba349a12fc441095503fe249832b0832198c3ad87a881eb03d480c40e181ca044a05dc0e107ca02ec20d825f01fd26ce2f28d96934718946e2857284130a9406c40578412015c02a9168841301d403b82091a75238e1b4897a91b31d0c41e48d39dba1b2a467c1a913f9231e0bd8dae8af31524285857885230a4414a84432081226601a8eab1eba1b6243cc05f21a1212e0d489e28e770dbc39d483f809609247de481391b2238c342868f0d2224e22b0c56123b61dda2f4c28f052a17a2304c3c713f917c688c876f0eee34f436a8a2d20a5140636286cd20b911e67be911888bb08842fa89c488af00c48cc44119026005c1d48e8d0786155c1c883e91c890de602580870c1226cc763434f8a02383a0e0c4c3098e303a08dc8a111461a0445241138236044a098ca7f029e291a08dc83f06120bf418582dd10f207041a68361020e07840f28131069e01ac08d434f88f207940f085f100ee0e34208837908720fb423d83c50e3904c643c810703ca07842f8828f02622264463805700ed04c61848879020e20fc1ae8361061604c407c829718c62d8c0a7803b1892141427f85b108ad04c61a7883f10f20d84184830b0462212a08dc28f00ee274402b8e390262117408d48c7871a103241acc0d106a302a460c23511812176340885c918345f491a8bbe913b226c05e4277865e09dc1b5486d8d0221b2061c333069100ee01d8e6f07f2030a22bc8c1118a115c467453b8c4e356a1a7c53b069d22661a68d3b0b86103a43dc87b16ea0524609487b829a053c5a745e797fa47fa238c35f09b50d3e2f385fd05ba0a3c041847106c20d3c08881151b1a0824787483f85ba20fa425c86b10d2033c425886490f30b74882483f8396441208dc4b10bfa180c24489a3145e046c41f4851858a43d2427cbd7182518669138b50819f033c30c484d828e050c5d5411b909a213c08d883b0d1a2102427c87b0d1a21da426c84d0d1a214241fc83f10f2046c427411385ba0a94089485390a63c7446348439082210c340883e8a7714ec04148538d1a1a0c4694835897612dc603448d907620d4246884288b7363c61740cf8276116c067484b8d1a341a245c3c1095d122644c848b10a61224425448b8916123444e496983820cc40cd41f3865e07cc6c6496592d2259278ec68111953c4e03191509dcf01b48fe8b0691370f0c90244198926106244cc8a51136124c42648398bfa17fc35647a59cf2148222ec5ff0666363222dc45d08b6225a30cc0cf1076115c41c40cf9082226422c88a2818b033c06243278c320c9c7e387a504663d124d9c6cf0d3a1b2c69e803113653b4e1ef8f7f1fd53b0e21784b71cc13afe2ab83d09d3b453c7184e8980a23eb269fcd3f1e053a160478d3d0e961dd2740c0131ea903a6029809b00ea01dc4ac80e9212d39f676e90228c4b189433a4e6d854a41da734c36d1da939861fc8ffc9ac301fc6b04e1f89a2193423c4adfa34a0222153c3df1f0e1c1a014c02917720a9c56f47ef85ca1fba2e3c5cd0b8e1122205c5cd0b76102a707c37509de3c4a3f4c7e90ee937960c18189225d37762c8858d03ea148a6edc3d51d29))) (q (q (ReplayFast.packedGroup 6 0x15242268d9a977b0bbc7f14bb59d0e38425b6c65901952d9e5de846896af135c4454b558b020f425a1cb6716d92cc63a58e069653385c1e84ab7815e44ba41ccb3100da2ada27ac64d107213d2577c54f0b323b72564d0bb20cd25f622083d08bb7442456c41f3976a1dd202ac02300aa07cc0f344638882155c1e843fb888646f21f2c3e508c6176c1fd44b1960213dc59442c78d0a22aa0cbc2c70582065c25846db9fd212ca2fdc74d0e961c1469e8fe30e0e0bbc8ec45f984a63c321cac5f90bf60e5206ec66901ba0f2c74c84af082e05a47ef86db0e0d15362a687168f67006c7b0457ba022356c1e842a7854e307a242c57b04e111562cc8ffe854f3f1c7eb8fab06de00bc5a1806d18661414564845507a6141c24283df054e3b4c3a686cd046a047c7ac87b30de63dbc5dc849112fa2d5c09d8f510162355a242c4851f5511561b78c3507be1d340da845516a92b261b78aef07be08d43a68f790de6047c01b813b177244f45644c3398662bac7448c3688ab08d47ac8d9b08aa1bca5aac6cd046a1ecc7b78b549fff19147dd4fe98cd2136c7ff4fe58c3e11227ebcc091f5612141188f79006e3f5a704c42d1c113f5e118836f07be4674379874d1d03001411d40d181a23a0245ec0d1117915a6068856893a303444e8406b81a201aa49cc0d112713a5e0688e968c43034431040e181a2038207ac0d101e90a5e0688296818b03440624d6181a2358277dc0d11df50e0606883808e3b034438e4b3b81a22cea76bc0d11dad20a606888288c3f034430f4fb781a23eda6abc0d11aad15fe068857e882b034420a4d2b81a234aa1e8c0d107a100b6068802c9f8f13fc7d54fbd828e2ee27dac66909a9129e253834884771c140da9001023e3d647a98fe308aa054611d81508f67047c3d98bb89f6741f41d88d4a9f5739346084fa38886486c6c64fa1887210ec8364c418b8a3102756ced11d5a0c6a7c7c0af20d939f62a78e7c86cb0d941ef4f8784823ef27c2c54f0b2e03725a1cb4314e12fd61f9906c88d3034428383d300fe0e44279846908ce2fd2252c65109493c3630091d09de73c342594b439de614145a14ef78cd23cca779cb5d1821192621b8ef28c8300c48ce424783da41f2121c6410c9107fe025874b0e9e34f434e8091011e403c77b82470486037c0ff453181a202a4022802c851b054c73f428b85160a3400a41ed83da14c46c44f7f951201b45804f7d8c261ada7b6c6130d593d8e32692129e0305c40a38efe9c4b1544767840a8f4b0fbc1f88f090f4917be2f78e249b9b10cc6e64ccd9cc61d2a472c4d5113d22b6342868911591b7602886dd00063c020fbce2f1c0d07c606881f103ee00b21a4c0d111ca33341a44eb59ec60f7a6b1cd8911bd2bee09f8eb51ac51aae3558afb17713da611c8fb08af3017c7e482390af20e9a7b2c3610d6d3d8e7bf83989ebf419c734874a9ebb07ac2c746bf9a36333c2878d1e842b085477a4639986a03ec5ce44198bba106435f86389d6709d42c84d4d98ba31442878c60889b113435c45d98396353214ec5d90539383e2fe85ff0d5d1f1611f824915e90b4615982c304390a76168829c81cf039c70742bb85761f1247ac06d11e90c3e0b1830e91c7167c4714d6b899635aa29dc5ff0a7538ae01c838285e30fbc178466da38e19b2512c0371d651f4601b918a8f8b0acc8e9441387ae2892100c1a304010dde1b7915886eb17bc2094287850e38aa068c7d10f8a0ddc1ba80d09e4705c45dc4ebf865e47da756c319065a0daa6f7cf23049208fc57849c58352271220cc2cd0831379e13c82e104ee1652657ccaf04922c1a0e0c1c1190e13246094d4184623ab46a046d780621b5a6c7ccf1029633da6a8c60105820b142ff8d50976b3b743a548bd80fe110475f461d9b1e22f226fc2b31bcd103e02c91fa85f30924049429580820f0421f8bb50721055e083810502ae13340e381c303963d74020802100ee103c1ea83c103c20a54059885f0b7a12cc30e833906290a5616082951f9e02c417c8e7282af0a540128107020a01041ba8def0722103c20183ed086e1a540598ded09be055c49c4def80820f046f781891c2612b44cb8a0e9bdf37bc14a8021020a010489780769ebb0a540108107020a043402084cd00ee34bc7ae840f078212cc8418a0e881f01041c885ef07da103a7aec105052a010401080770bfe44ba7aac081087a25427a4c1551ad93d1e0aa817f1f9d3d1606b917701a51e8e02182a502be1e8a7a0cd951fad1e0e01a87828ce319c43be4f3f852a02c48364f3b89f2141478f803f07712e365ca84b917192e8e5d584bd17453cd61188b609b73257c6dc8b749e6707d46c4858c8f371e6c6424f2d887e41b2792c44120d93c8e627823d16153c7e2b5888e9dc708c47714f1d8ce6164278bc05903ee148a6e1c2511b8534fe69f87e49d1b0ea4746427985c209e434c4b6584622d92768d10b00563f9216ec211007e01ec6a582dd03cd3a0604080552271262e221898a9c4f08d471391ae9a4f319c595806d155d106e171832f08360b2407584b2920717bc48145b38b661afc6934b4781e648aa3c8ced1093114de2f185368e3710dc23d46f3a042022214ec791053905465cc81510de61c6a483cf05074d181e3c38b468a731e1c48340e59e2e027a068c5390761) (ReplayFast.packedGroup 6 0x5243c3814f054e22341ef8e890ea61d9c7f3913315f11aa636d84f7173604947d680011ef22d941c984b1024a3eb40008f790d520a9c1ef87530ece1d2c0248e890aea0dbc4ca8f9322662d0a36dc4b10db6053c01b919d18c522368ce8c6e8db71b6c27c888c932b4674565488d96f2464c5b446db896204941ef874d0e5a1b6c7158b748db73eb4000850f08a611bc5af445387be1d347d680011fba114c6be46a9829a2d92258c125026e13e48218b9a83e713e40368ee703e638d401b80850d9634f46578d4483e738d45bc41379f5a0f7c0008e2e824b06a409281f3241a04dc36d84b11932083435444b18276483410681a9072612c444682a7020e38dc1c6807a911b068c0a685e7144e118236dc125035207cc68986db024a06a40f9920d026e32641e9820d0726223415389950f0e020421e90c116aa47824cac1a9024a07cc5ce488d835204940f9813702922e7236dc137035204940f983930db62f6c68f46db872606a409281f3026e1534153820d23c208e403683df0e9634f46a28e8515a915360a68149174d12c64ca8ca2826f04940d481f31a26049410681370a9a12c4354c405003904de0d4812503e60e4c258854d026e0a9c50f820d21421aa471e825104f504de09b81a9024a07cc6814137834615342588125035207cc036836f1f521dd400080030e9a1d2c366873501120e641cb850b082e223438086dd035204940f9850709e61b6c5ff8a2b026d1b6e69e870702d2351411c89f10a761b6a446c6ed12ea13cc09b89bf15c5153609281a903e6410c5ce44b1824a06a40f98227a41a32620f9c5050726089c27c81f3096201b41c98e4d161627745be854d02920a9a41ccca5029e2df2258c54f0b3202f425844299da20834152842889630e4c2cc8ee5054e05340a48e7d027601b4106806515a613e41528ed1107210a628190770762184c6b1422789f208347d941f383e638d464d41f38a9e166405e82271c6a01441c98ee5054e16642a7870103e6327c7c28edd1662329a0f9c5990a9e07ca113c3931dca0a9c036822709620e4c77282a700da10a42cc806d041a00fc1c98f9d160e0a9483e850320ee008c1d8807911ba358a113c3931dca0a9c0368226896314a425891fd160512c67ce84b0844f089c214ce351605089e7ce84c5111a2b32092c2270a0a319c09282270a0a10a463349bf9eee08947524429885226fa5edc14f029a051c5d982a7132230124dfc4e1044d10a6113850508522f6a4d3cad5131e3ba2214c507035200fc1c989bf02763a4c6da840513c60c1415284f3223e44c406d8429020e0094153813f134e3b226dacdb50a0e06a456a898f1dd20a9c91a8f111e792f6e1138505072626fc7428bdb1a0606a40a68147054e041c8848ae3134e3ba2742c1a90292053c1538b33144e3ba25edc1a9174e2b544c7814d17b504de09b8e7721712f6e77482a6939b27346bb45c39dd217042e149bf84621bca2e1cee91ac23bac2e18fe70891089e7268227193126560a6814f028e0a9c5bd899117b50fee0a6814f028e0a9c5bd8eb917b5089e27c8e4d1932393411381a918920f7c3a686cd024a0e4c1fd82a7136e26fc4ca4bc3876243624dfc3930762436458049b7806e41724cacb7d13063ba456643fb8fca068c64d865907ae407428184f107f60a940b28eac87f70f5c4c18acd0eba3582113ce4d07260fec1538227035204946278c4b18162d7c028808d07be3b4c7d88eb50e96105c11c850b1a7a1c1c0b48d01020e26dc88487a313be44bc33989f09323041c88443fb844e39341fd812518950fee02887010fd213143ba8e85029a1d340b4888d0d9a3f5c4228bc307f63132113c1a9007e0e4c7f182a7044e393458589dd189e014c1ef90f121ba1d4c0fd82030f561c344688239046209ba2edc2310e31089e0d4822713222c0c57883df0e9a1b347f08acd020e08c437981470bb5264677489cf136e3f9c1188995028e1bca113c991044e29e24c8cee91fce0f7c53c874d0d9a26447ed8231137d264611889909fc739346248c2f19253f5e5af884516e93f1e1eb90bc9e5f101c7974fab93c642e409b912c9b0310f40ae8d81026a02c417b8e729aaf10dc1e980811aae25dc825401da0fa0594152801c9d9310143ae8ec90d293da60238b669e7b10f40ae86950aaa385c5a280b107ea3cf40994f618cfe13627a8c40513a23bf2788c07f086e06440ae8df11b0202c46cc4789804e00440f347398cb20594152831906360cb417d45478a9e0f5c243c081087a0f42230d0b9026e3c420a0c6ed1c063ddc2a3814087cb19bc3c441418282118421990b507c9120e24183dd0e9634f439a870709223faa241c48709061ce2772c5990a9e4044143445f896e117a4bec15505ee04d22a6c393007e08348788e3d1ed209ea1bdc55312f907c60f8837a886310c42a649f189660f2c2ca473993e21c1a247c3df0e961cd43a987670a1e15147d68ee50aee123c39c46db8e6a3fac20b8d3d0e0e05a436d4e878bc23e22708c4b70d8d381e19f863c8247048c383454187a615026d4c4d3113d368669d8da09ab708d484a444f889e0f72141c59d0505349e0328d268a8310f418742199a7a36a202bc59d0c120864020854100ad0a0e1298f0d050530ce3c39038983f12dc8358b628d831b3438286c0889b)) (q (ReplayFast.packedGroup 6 0x1cdc0338015009a04941c980dd1782029405b40dd809a13fc06e40b7816e340a06ec0dd014a07fc1c980671f020a9c05b804d024a41fc719882503f61e1c28586bf087a0f4c18783b70b5235cc46f8d0e81bb013427f81e9035202dc033804d008e04941c98e330a0a03747c082a718ce04dc1db8b2b143e11a209bc1a9016e019c37c8501166503760d4804707262e9c56a898f16cd02de033803106de050406e804d09fe04dc0a780b7009a14140ffc06717663ebc5d841e98c82019a05bc36f00ce00c405b81419c6608d42a491af0d8e47e436540b780ce02dc00ad021002902de06e80b6826f38cc03340dd91da019a05bc0b70726019c7cf82a7089601342828e330db6053c0a38daf02f62d2205bc067006201347198f79029e08c42828b6a80cf01340928393016e2f041ef81e9026e019c092874d0d9a34d406e8a56826f0f7c02680b703d204941c9874d0d9a03745e080670e961cd47f584170e9a1b3402680b70a0e07a41e3812506de25243b48f591486120c6ab8a50816f0f7c0f48067024a0dbc3a6874b0d9a34f4383816901ba02dc36682350ed23d64044842d0276396c53040b78e9a1b340f48067024a0dbc52780b7046a15248d78a4301122b24002813b0bf6294206ec037235d019e80f806703d2013409283930d9a08d47b78bc101b9019e1ef81e9009a04941b7874d0d9a07fc0338945147629047f083651462037c51940678e9a07a4033804d024a087a033c1ff0e961cd43a6804d028213fc033835d0d9a3f840f4855b06de04dc0af90fb14b2188c112913d05f5089612781850502074435085a8826f04941b78a5714a60d9424781371486294409d8d6c82831b347f0839503d2019c026837d024a0dbc1c982a7006613147d4896714ae000427f80df072e0e645628a690a1a05020ffc74d0d9a07a4092839303fe28ec7f082350a92047c5189095159228cc1538eb9147907fe3a681e9009a04940ff821f8d9a257411a811f1ede298c06f8a4e83ff019c3a681e9024a0dbc1c9821f03fe0a9a10fcf751b5e05ec5328f5883ff1d343668d5b03d30134092811d8a0a2aba06fc60908c102de37686cd028e10cc7bb894301120894001812680cf408403380b7046a021c7b7800501ba037c1c98125009a0a9c5e0811d14fe051c2a48a6115923ae4540411d86de0f7c11d874c81bf0134092814d027e29841828aaa81bb049452640b79966019e0d4804d024a0e4c03380a512c62a0c1188f6f14aa2f0455c814708c22982052c5050099019e044804d024a14141188a82809b40840ff91c101b900561ef8df31cb200c4026836f0e9a1d2c3a78d3d0e6a0a2c34e8d450e0e0e547ef8dcf00ce07a406f832905b2088c10f8717002a0f9c08e80b70149037681083fb01ba393464c40dd81ba0f5c27c8b6d03fe393464b8faf19350fee7268c491db207fa113c1fb23c107fe72683fa81bb03747268c9281bb114c719813b01ba13a460b40dd81ba114c719814f16ba1cdc5bd40dd88b2099411384531c66053c09d8b5d07263e7c1538031101626044bf80dd10723a2480f81ff089e35f206ec22708a638cc5ae8459029e1664577874b07ba419c25a84c316ee03745bf445988a638cc09d8b5d07263e7c153880b0e31114e1138051024a114c5458459241a47f47d68bfd157511660928d4114fd114e11381251512049471a8dd70e8e116490691fd08a62bbc3648a5688b338d422c8dd7024a1b2452347478e561d2c814837e844f39346498e4d1602089c3a38e3302760e4c7cf82a700620134726894f0e9e1a746e7806703f603e41ae915b039a36e24a7c14702760f7483384b506ba3e440e8817b17b11d1e7268f7f044d14065138faf1ee2347a22bd05f20cd0fee0928a88844f04941c983fb044e27244ca814f029a04ec0a382a708ae010c3a38501129d115e524845716bd26564ca83fa9393312c22b8a8a8a03115c6244227844e0fee0928b550276393438c83fb18962a2c0188501182d0fee09d81a9024a0e4c0a68147054e253c018880b07f632a44e48e1090173c3c60b869d0e9e202c1ee494f808628d44a78a5b00fe05ec054910921520404084862101c91c6638c8c4b1d262dd238cc14f168619045af46c9807204ec09283931f3a051c15383830e661cbc364874f182e419c5308eb91559116635d84590e312d560928e351c662a225a1c12518162922523c231148d2cc611a8fc4960f195c2e982c905ea0c62581cd3519352b4e10691e0959708d46a44125824a157e1ef874d046a15240da855e951b0a940af900a945700dc8f249f18be22c924dfc2370d9a3a04043447988f204922dac5b5173126561ef8a8d0e991bce8cc803716e5089e2ad91a683e708dc3794125844e13fc446806d03e604946878e891655089e0f98226911b07cc09286a918cd1be668d814f17611b6e56a814f166507ce27c85050db607cc10683931f6512c67268c4883e7049425886db0df214141c983d703e605243c382a7010210f41e8856724311be609286db09f201b47268505159a3a245bc41f38aea04dc0f946db8a0a393462481250d5308c437c44b18a0a0e4c09286a909f20834258803f0db6053c87880491c9a3eb465046db824a1aa427c806d09621b6c8fe8b788db73a24566845315a51aa6258812507261b6c27b86a9006e) (ReplayFast.packedGroup 6 0xaa40cd89c9004202ac4fb49c9878a153c69584d50d6e18144e4858c818f0a9418980d302be0f141e083d5120a03c4031854f018e41f401183a104123f34075845309aa1adc3028de30b210826281804307aa310c10440f180c6140c2a7901100860f541e282810c1207e438c907d00460e8414283570d920b24075880b0411034e2b682a50ae20c641e283c107aa241402184f10a9e034c28181f51cf202ac41340d38a9e404415290e90636140c0698a310e8d034e152831b06320cb4874804301a60d5c07881990eb124161528043221202a40ac91bd217235a473c83b921ce43946c9839f0d92392c8198904948f1b146168b951b1e3242521c8dd00b214f4039477180b2081401f8771005a2fd478440b78e3a02dc7844a3d80b2081401f80790742077407a912e947700fc7a24a378d6e3ed43574a3580b2081404087710a011eee3db831d0f6a099c3dd47478036036e02180db0772402c0318d8b03ce008c3a34a33884603da063c0c700351cce3998838858f220416388a88037006c8904a31864a0b8446945698156036c1dc83eb0f8615a2516c681126914060408500882b01642c18415074d289e44088a70d1222aa510c8a9114e1a3c44049c9873a2176244885c90c32184347886a938b23b46c146c980c61b224c3c3d5236922b62ad8505035227144c38dd71405221e42f802c910b28b4043488391da447242ec9650236343242dc887115a2214441485990b6217442c49c1883e10fc1d38583096526562e48426900f201c20c881e931f11048a349378536134a239c58308e5214e44988910d022252420c8531081244e01590628c7b063c31e490f9226244449b8685121d08163018204930338b46a8445989ae116443f826d10c925fe23f8ee892bb116c44f494f8736223a4a4c1f504b216424a2c4a30b21247616483b900c5234e16888d30439215602c804310a9246e47686730ebd23b619f833b0b21234e6978f5c90ab029c776810321ca03da41cccf1172a375c64841bd837a0a12412cec102651d3e106874e902f0b8c039480b988603da3f5c02703cd034e021860903f2034c1dc80631bbd1ad633484cf0d691e3e21185468f1b24d4498868912191d7e2c6839b096507e602180210056029c90f81e705460b248c081f88eb30b247828eed074234041dc47558e320a123a7c03f239d1d1e62183a08e673bd46568ca7181a2dfa395d1fd19611c661058f051a5519c633884bd096e3bd465346718e323bd464f40ad8a9e1664808801b005602b405881e720da082c90f91810ce11c662618baf1bae32b236ec59904a21b72383d03b20ea383237fc7070ea20f743a687550e5a1bfc1bf81b918251c1e37c81b90dfe1faa37ccef518291bc6054804317a2036a36ec77d066609f2140c59904a21df419982808d93432c241cf05074103c61298d7f0b321df4078806d00fe14142418043067e066c74b81df21c91b168718c408d7f1a0419345fb898a1e321ccc39920cd177e02587008af731ac2618c628a8f0ee41d0445b902e12dc22d450d867e3ee2280cec11e1113ee01b8c3289d30ee43e142198e96086403444c78bbe25aa247cdd307b9120e25487a888e712a41d3445f882e125222cc4d710a9114e2398098889f12dc378400980123bfa214c14f07cd0fee78982c880ab083401f805523cd040602182a502be040480443e7897210bc3af43998e9a380c22f43959d5243e216cce970591091e71c80af005908ee1b084d2844b165c32784fa82a700fc08390b702a639ec0be85be83ff07fc2cc854f017a08ea10fc16f1e4507fe00a839503fe2c5c28282d883ff07fc1f38015167608920ffc3990476005427c81ff1846153c1eb839306fa0ec43e18fb7002a091c2a38199109205b40b78adc83ff0e541f3823b002a014c59d83d71ac210ec21c854f0cb2251c2b9906d043e07fa1f3c01518ae005454f8015073213e46708d55246e1b121ccc50507310a360bd828c878f0624709423b89f208ea1ccc01519090e0e231857a86cb0d0c26381b8847708ec00a8cdc8653250c7cc8bb88477141411d4247802a337a11dc3930476091c1da8382848f00541b283290476091c7728399002a303c36e8bd30b320e4c0ac8428873316642a78edd00721b2c3958ff112860dfc7108bb886530e4c19483b504760e0e2cc888e86cb47f464543298476091c77285990a9e00541948b7111a63f82194c54f002a375c30c88d31fb108ee11d8015188e0d9453d803506523bd409d83c686cb005411d8c47048e0ca401c801506ca301c083838322121ccc5e386d51fb50d9600a86dd029a2f1c71090aa865308ec19442478a0a08ec1b28399002a2c7462e8393048e2a621ccc36504760e542cc801507260fec1238a9915fe28dc01c839907ce2ba2123c4e5048d0fee00a839300da10a49018afe87cf057c1e3ce47182d0e660a68ef4872b005462b436584760ca400a8b89002a375c57f80f100da303c7c08a86865300545b08dd7188d0b6600a8d4119090a2e192878e8477141400a90d5190908965008ee8843f161c6bb41ff856a17f450a901504ee08c447841e991e209b448d89c11239050605580a9089104de2e383d0824b0204054802c81bb28842c740b787e602ca052c2ad057208748f940679ac222f4796404d857a36243ac401580ce))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc069805f01b6137c22940db9c5a0d6453940d3818e25cc05285030eb614141ba821d088e153c0a18199053a0b9c784866301b605043a182a50e8e0b840694141908212343628cf681b7198c3ad857510760b443a182fd0c5a050406d429d82860dd40638973014a140c3ad84470aea0bfc1848167016a0a74784866312ca0b4645288a110ca21dc451811b0baa0c9c635429d8fa60fbc14e87bc82870dd40638973014a140c3ad8505043a111c2a7834d06b20b44173834901a60fcc07e88410286046a1f9c2a50e8d0b9e01287c90f5e050c15280da85a302941ac834d06ea031c4b985030eb6141410e84470a9e04ec0af873307de0d2408d80d3019e19c442c82d103fa0b9a1f7c6970fa90dd605280c709e2153c2cc850508aa032c1ae86092022140c79d830d061614042e9856911b10296063897309a60292145cef5188e277c2478c4c814b0dd40638973088e02942a785050a060a2c1f786451e7615ac2248a1b07e60fac28e8c6b01fa0a9406d80d902be362c22c84898d8a23e461643ef818e0dd422380a5051625cc28283ef01fa0a94189862d02560bea1f7c0fd054a0c6c189813b02be18b4302819908920fbc24486f919ee34647ce8cac8517031c4b9850506ea31ac223854f206e358401380fd0f821edc83e828b1b6d111e2a780811e122604222844720da087614982ad057222b410e907c814b0dd406389730a9e14142b786451e7615ac0529011092641b478483ef14361ea42e244b9898212e461245c58ad6153c2e28823055e176686389488b8b289c7dc858b064a0ba4067889e8adf14141dc889311161a4443e44939ae61c520cec019004e3d040ce4375818e25cc2698374883b13242e284bd18750dd6278854f0b32404430480c70a061404065845512e60dd4249813b0ade164412882fb083a0c4415281c0883b153c2cc90110c1210722b7cfb90c0a371c36e44938a9e16648088609018e115483689730a0a124c39980ab0a9e166480886090a0a0a0414283e7243e007c3c7449386ea18242a785992022031c20ec45520da1c5478483f307cf153c2cc90110c120a043aa4375818e140c4b9860c85cf2a1c5518aa107ce292a168ccf317da2c745c78d371549031e063864f09a6031c2b7864f051f259444f41eb925a24d449888b51212124c20e414382861e1c5c68b8a82870704261860702862e8a063c56d018d07a6118886110d107064268787169904ae19b911c81df23c44878813019e07a413689110d1a247a069c32505a2087469781eb0b29033e17384b90986316a063c0c707aa0f041e284f10a9e4044069828f053e077c0f2812b05fa0c2475f8f05005a070407783fb01860dac2e4837509a6033a098c13112be00d40d88b60819f151c42f813502f6033c2ec8c6b10722eac59a8abd1a3a00dc5df45d9913e0b9c118886685cf31b425e8c5881df404475f8f0506be030c2e4854701de109a0e0c54f202207d43178f8f059104ae06981e503be078414f828f0a9e404406383d507820f140e0812b05ce0fee332866b20da3c1401680af07e20fea173c54f07820f5406380d3053e07840e0812b0c0a1b9c18b813b09a60b9a174c857106a219a173c73312ca2682095d01103ea164409589570dce250463588390d8a1162095c12b01061aba095c28f0dce2504095813b109a0c5c41c8335059205e46dc860714d61e0c60141c181a607940ef81e1053e0a3c2a7901107aa0f144e4827c81fb1ccc6dc884d0c0e375c5a640d38a9e031c1ea8629115a034c518832511a60c6c18982e905ce04ec09586050d6e23cc1dc840d109221f44388891105e03f4444412b8d5e293a069c0c7115a153c80883d50036034c0958ebf0bb207041ad866520da0ee4364483584ce21ba412c835097e44da364cf0500c61b24164810f1465070626b8605063204ec44f87331dea07022ecc12b01a6031c1ea85d909aa0d6c2818f6c8bb3135c3418a47113d04ae31480d30036031c45685030a9e40441ea83c106360c4c0b382f302560bdc3cb906d129218142ec84d51ef917663cb82b101ba10344a783f481a7006c0638629115a153c1ea80d3069a0d641b085d90c0a0c6409d81c9113e19c443382311049176680881f5059222ac0e285d9126d22ae1dc89208d071a0c44f48a7914e22ac34088a89243259449040d387aa0ee418d81550626140c2ad80d31a5a068c35786130596224c44a887d10e2177439340d380c60c4c06386290a9e0f5430280d30b21293e4a0873281a70c4c19a831b01a641a412c40d3863604ec06949f7926a24cc342890c904b3bd462346298a9e404406383c50c12209410589f705021c6490f8f05015a02bc076816720da026418c831b0c523aca4fbc825041607740f186090a9e40441ea83c5067216444e4c3b911750ce61ae8313067218a41ca48bb84a2460478280f507411a0e455868311510e561ae8394904b0f541dc801b0dba1824281854f2022031c27890c1050a13541ab835f0d92259448288250e8622ea482c16705fe46ea069c9651ae6268439940c78ada15c41ea83b90a9e4044152804300c603c405280c71d7e28c483e80230742034c81d82e301d60b22069c54f07aa03c402180a5018e28c483e80230742140c62140c781a6057c1e283c107aa24140788063054a0c4c06382d1064a) (q (ReplayFast.packedGroup 6 0x39e0388023014a0f141e0856d0ae200fc02c83bf01a6136c281835b148628da069c50300b2081401f84f10a9e034c75f80bb038a01d4039875f1a5644bc3378f8e81a70164102803f01a6078469583130636071c0df80750ebe246c55b882681a70164102803f00ee01cc48d81c31a761d7c24e8f12818f084414f8359021a0bb2052c02300e215c42b685030a9e02940698613018e3afc073880906d5039e2a7856d004601c405280d3007e01641df83c1041a039a063c03f00b20efc2b8856d07820f1428182050a0a13c42a780e703c234ac18980c70156029c07fd06d05ea44ba073c059040a00fc03b80731236039c08882c903b241f2073c4252079034e0118071014a00fc02c83bf0ae2140c102850509e20ac4157821121260a7c40b83130636031c383815922dd031e18d8313081a44ec0b3848b209a209a052c03f00b20efc1e083c5040a089477283c7018e35cc337906d083e3c4c2568d3b01a6060c89782c906b20bb2038c071014a08ec26a40a58a06029401186130a9e15b40388ebf068200fc02c83bf0ae20f041e282050a0a04bc073836b0d5a0fec332802b03b2077c83682c908460fd41fb840d10aa340409d816901fe116c77a861d181d03fe37f8ef5181e321c64486fb1d45039e09780a50a9e15b40388ebf004600fc02c83bf0a060814282806d041a039c15281f920fa41dc16487070206202c884819881cf008c052807106be2594036812f0a06184c01f8059077e15c42b683c1078a081428284f1081a052c0738297022200ac0ef80eb120a0c6409986050e86233446188cb117e22dc07f88c882971d3c011414398462e2466e8c850296337a097c56d00e20d8414740bb820a044c83b8d3a814b153c2b680711d7e15c4281802300b200fc282806503fe0acc165821121260a7c172835b06b20b8c26b896500f20294884903b0336310c6c380c3015a07ac46a40ad926228b449940a592ca135c2b680ad081a24ac49888e1116a242429580bb125e0e6c4964071804600fc02c83bf0ae215b41e083c50a06081428280a50c2601c426984d50d5e3c3c1fd86650cd6103401581d920da3c2c16440718a0602940118613007e01641df85710ada0f14102854f0d6e01c40a1820d03c2080c6958313063604bc30281670b22029c7988de28287140c05286130ada15c435b89651342050c0e9c0ed18d5050e2b6828480e3140c05280230c2615b42b886b712ca26841e280590a9e3b9463580ed1a5619e41d083a700e227140e940a58046016405290dd09a902960118571007e15b428180a514861ada076c90d11f609b447040a5804602942b8829f06260844157856d00b2081401f854f0c0a35cc4a482ed12fe042c89d8796815b085464b40a58ada411a011c0a5004602b410e850507720e7c3e182811e11036e1368c6a815b141406d80a50046153c2b68571043a40440a18ebf041203b4056420981b60d641ad84da8287153c2b69011014a08742b883c10a0a036c011814301da02b40cbc8ed0ce612ca076c54f2022141424e841f01da16448368335131d050e2b8856d014a008c2a782af053e065c334814321921e5c4a44143853e029415885710286008c0cb86690ada28dc154801b0a0a0ee428188dd06360abc2a78167041240cc4a441978286136c06d41438ae20a7c18d83130ada0f041e285030a0a036c01184f10a9e08940aa81c7037e057c6b983b905da10340a184b30742209c01083f48287127442f858d073a34aa078c41f087e12b481b84ab003e11ca06dc0db12e60294011821d01e2050c0cb829d06d60b0419882811c250a7601180a501b608740788143032e153c17341978ad60b6477d854f056a0d6417087e3050212bc81b85870f75050e28184f10a9e28c42b9838306163cec3f540f18612008c06d8efb12e6029410e829d02860b640cb856b05b214142a78281206e03c40ce87b70f820af47098c6b1b9236da184c0db12e60294011854f043a0a740a182e79302141414083c701e10b667168066828713c40a1429d89e2153c15a82b1055e019c0a1856b037a0a0621f8f24837b40dc0ce87b70f82063612c8db718d5050e281854f02831f3c1c140f19e0a03b42568473095503b6212891c81b715b44c340d3853e077c0f282d8818f15b41e0854f03ea122c2c88f731b91029601184f10a9e166428286092022029406340ad8772120a052c3c5014a15c406984710502153c2cc90110c120a141f381e103f20c6c056816681a7182428285990772034c3be827f03c20ce2069c35d0a9e16648088285208e078c0ee88ba814b008c2a785992022182428284f1014a031e22a906d0a06107c1c1801f0a8d0296011860905020f142a78599202213c428180c706ae0294069866f0ba63cfc20f8719120e162c13f40d3a02207d40c6848a814b008c2cc8609014a141406983b901e1034e3a18167106d031e304828107820f142a7859920220a141f381e303ba487c07680f5095902962a78599202213c42818571014a3d1c85382f71e7d02961e09011014a07d424584ab11da411c86540a586ba19cc337833905f6174c0f08317083e06f42564023818e25cc2698375043a0294063897309e2153c282850301a6191479d856b0616030c8088a3103ce16342e98023004e1e942a340d386ea08740638447014a) (ReplayFast.packedGroup 6 0x83414384d701b601c403980550b1e13942918f1703ce0b0c1d881131e0d0156282801900a901ce4d08cc119a2320c22b8cd680e31b9c3ad83128047166400c80cb07ae14141da84d31241006627c80230cb2156c467802300e20e0403f8f5500e600646fe86491ba206aa00cc02300e20e041eb80cb00e61f5400c8d730f821f4c34785d505ae31ac225855b0b661edc3de826d03c21ed2039c0230f3e01c630480230cb201c4077802300e6251c00cc01900b2081401184f10a9e15d405e85030ba21d744a88027063a424c3ea87d30f6e0dac34c85d5065a1f5c35f87be80e7006402c8205004601c403e8951004a00fc1eb8163069a11f423d80bb038a2a340398075120603dc897407d803201641028fa1004501c6077801900b2081428280231eaa0f5c22584f10a9e15d432c8973017a140c2e8875d12a2358403881990f821edc3e987d50f4236fc2ea8c6b0c7636dc2c387d680e3174402c8163205a0c6c23e8605054a07846cb8611074e31ac2c2807100fa1fc413487f280fb09b413587f880e31fec3fa82671005006601180190702141427440198c12008c278854f0032165c80880a48033008c038807d16a6153c05e80f100320ad413b90128033153c5a98503017a1964278875d0032254413b87ba81e3137c19282e11a5e379a03ec609004613c403e85970c9a383c052c503014901f6038802309e21964282850300fa17f42ff8e2d040a216c02489b5145e2854380897881df2d4c01140d390ea21f444982cf1121006627882ad05b61d744a880190fd502963ae87cf12a101f63ae84e912a101c6281850500460f5c278854f02320ee41cf87c30eba40da014c0db16ad008e0118059040a00fc038897300fa00a426d80d3041a07841088203014a0dac15b833306620a0425740a592e6140c02c820509e2153c30482d9050205042b580f1062607040de402980fa008c281807112e6153c2ba84d700521d6c06d80a5041a0844077836a814b01c44b9807d01b6140c014875b09ae153c2ba80a5069603be19683331d7e15ac16840db8912107425c9229184d02de05b8b05182a05ac5ec40b7843e2b9c0b68ad8814b008c01f807112e600a403e8059014a205c1b540a580e225cc011803f23e62594281802900fa135c2788a3500b20814282854f0b3201b41ab845501960664061830d03ea1d643a188c4805301c44b9807d09ae008c02c803f005207840ee8d95014a02dc3b880251b4e1f343d887c10fa606bc34986c5185902de32282f50625029610681dd12e6135c2a78965014a19142b590c7128a1dc2052c9731b2a077410181e1041a0c4c30281270c2201fc407818d0ff900a6038897300fa135c011854f1ae6259405280b70ad623b4441803f09e2140c51a802911a902de011807100fa25cc2788503007e28d46b980a50dba0afc4b284d700b23eec06d80ef016e0c4a077c07112e6008c7dd84151ae600fc8f9807d09ae016410284f10a9e0cd417a83370b2a41b43d2885c814b13c4281803f146a02948f98059040a153c07786450ad6431c83681f50b220b2405782fb050a25242518d610e3a0fac188907502cd03be2788503007e28d44b9896509ae14140658fbb021a036c20a82a501de050c61c8d07193a3fec5d040a5807e0abc14f82ed021a042c32282fb219901f6011850300e225cc2ad80a50c1e01f407f834d025e233c02c82050a9e02ec140912f206e060c012829a81ff3b942788503007e28d402c82050a0a052c0ce8609040600fc02c820512fe153c1409037004a03fc322856b20da107c0cb8da10942252207fc54f00b208141409037004a07847dd831b0626071c0df829b138203fa0e0c2f520d906764b9854f23e60a0481b8025004e079c83e840d1e3641b4322898f0cde0c0c3088c6b03821f643ed826d0fb9052e2788503007e0164102854f01a60784101814b0c1215ac0788281062641b41e3882704be10946d2414b807e016410280d303ba153c2b986450f9e1dc2069c54f23e60a043c4903680fb01c44b9850300460294307807d09a63b9401f8059040a25fc1a680d312e604bc0ee89650296105401287cc829725cc4b281dd03c20164102834d1dca00fc4bf80d30c1202ec2b5857505a213c4281803f146a25cc28282ff024e28ec40f881d10421f7c34081c0825f0d3401f8059040a47cc05d807281a7153c2ec857280fb01c44b984d301a601c44b9802312ca140c052860f0ab615ac03e81e103ba0c4c302890f024e203c40f88210c2e201a093cf090c5a1dc203ec56b00e225cc01189650a0602943078ee509e200fc51a80590a0a036c7848415085a243c09782bf00fa02de15280b680fb2594189831b05de04ec0af883907c61d34376807d0006049c5fd412f92e63c24216803f09e2140c51a8505021a0a945d08d071cc2327206dc7fd101e1fdc0ce80da821b079c189802705f618b478440e780b208140318d3b00f1034e0388973004625942a785730c8a034c0ee88190ee1034e038854f0ae619144b9802312ca140c052860f007e0164102897f1dca13c451a850503a61c543c68f090ee21974302842d03be0c4409d80ed051502966b980c680e3140c0118059040a00fc2a783c5078215b42b883bf00e2029406985d709b619a40fa80e70c2628dc75f835f083628f43af8f2b1b91))) (q (q (ReplayFast.packedGroup 6 0x44bc0538023005231ac23c8838814f029c546402381ba0d3406780ed014a03d4897803f03ba0344281875b006a45542ad80fd0296210c011888d0f0e3cd207ec1c90d0503d606e8359019e02941a68e39007e141487840dd819e03b405285030a0a00d406e8deb03c20c4c18d867702be25042ad80fc81bb033c07680a50a0614142ad80dd055e183c07a8a2101fb03f401440f582be041c8ad40dd819e029401f850501ea031c06e40fd911a20e207ac5030c1903b601a851f0a06141487d835d20de0ed407e867b01da37ac0f08941033a0c6a076c67b06ba03b44a088df0e5503b61ae827d2372183a067c505019e0e7c10280590771033e28190f7006a033c1eb80bd02c6226c4d183cf1dc2154c23d83ed1c32486412e80ed06b20d340e290a51e0a0bec38e831881db0c6c4a081e105d231aa067c50309e200d409883cf1dc203d412e80ed06b20d3478281af019e00fc05d8e8281db03d401a81310c4a140c77083cf09e21414306896509a625040d88c6b00b203b40d7c5cf169e34aa07ac1310aa6140c77083cf09e2141401a90fb06ba03f407a839504fa079414f8fd104c63c141d383f11cf104c62788505006a15cc1e281af06b20d34782896509a606c405d8d250b9e34ac7c5912e819f00d48aa85030eb6141487b82e918d61a0c06781c50392072c42187a3026204cc09a82fd003504c60988db8835f06bc2b983c50a0613c428280350c1a259426989a118d606c402c80ed0b9e458c69541b18772222a0d7c573078a140c2788505006a43ec1ae906f01fa19ec07a827d0c1a0ee47e889410357237c68840fd86ba0abc30781ab04fa078419c831312820bcc07e41ab855e0afc1ae83351b460c5c4a0819d82aa03f207ac1dd0416173c90f81e301ea241a0ccc2571e39008e01187871709065e22585fa831b15747d5414380da41ca0a0c5291ac504be21b829481c306dc07041278902187202bc3af00ad046e30185ee815f0ae4057411996763ba2086c43f1e35042e2ab898e81ef020429840ef80620de2070c1651139006600c899e81a7152471340cb871a2f5a057c2c310a101c616282c104b23c3201ac4f90031008e0a38787168100662ad81ff0032212c011864f0069019e1d8888e80ab134c14740358a9e156c0ff80191096008c2b5857109e2140c0a081ff0032156c42580230ad6153c026856b0a9e3ee479940238032153c01180f700aa032c01a80ef004601c40298eeb00ce444415a836a80e30154065803501de008c00c854f1f7601c46a880af1b7a04643dd40af803e140c28284f1007e00642a790f1040607b413a83e50b2a19cc057405587aa0f1401a80ef0046006408585ff0ce619bc83680ff00aa03840698eeb06d60b8c0a140e181fe00fc0ef80e1028501561e280230032042c33985ff006a19bc83680ff01de15b427883d5007e153c02a858f09ca3c5c0f380e107623c1a077c0230032153c07780f78b2e3bda057c0af0ba503be00c85050762141400c81ff01de15b4097807101ee36540f086110e260c4a07bc0ef0ada00d401f8071003e01da038c505004600640ff854f07a201c414040ef806a008c00c854f20223ccc026866f20da03bc07f83c51f7503be00c854f009a40440748034815f0844101912f1bca38e469d8421015e03da01ac019076e00d2039c2a7183900d6282802300e601fc1c0801903fe223c2b6806712a6270c4f291ab13f200d426181b080e700641db8019004607fc2ad84f10a06223c2cc856d00e614ec3e1857e81bb38e487840d3a0ee0372011c0230b2e40741e2854f20220064026810b0cca41b406980ef01ff00fc10881dd048e44ba077c0190a0a0ec406980230b2e153c8088019009a03a601f807705ba38e2069c0230b2e03ba011c02307ae07fc00c8505025e03a47dd85370a0a00641d880d281d307fc00c802307ae1414097850309e23eec6b9885b0bfe1d746d6857e80e3270c72689e4805331ac11880fe80471414014803f0032008c03885ff076203a2038c0290046141400c81ff0216170c6b984d701b6046c08640238a0614140148023003207fc0c685ff0c0a01c409386630666044c06e82591f7604bc2bf87bb07de09e40f08196822700fc16182b1040641dc0898e82824f07fc00c85050a061814038812f03d2049a0c6c1ff003214146b9818c832f072418c418d825e0ec4429414b90d221b443541438762050a06ecd8901b9050e01f900700f20b6c71140dd8a9e15b406e412f99823934641412798a23934622411983da379a086ccc119a2320c7ce8c208217153c2b68f3281ff330453c8c828053140c2788019005214141da83d7004607fc2a7855b02161f0c03985ff0eba0f42039c0ff0dce1d6c039410b8a0613c41eb8d610eba254c4e18ee3137103fe4298cc1153a3364635908f162901ce4498871112a21f430b8685083100a60ff80190a0a03fc03983b501de15b401480d38f86214c331857e805301cc00c8505076a156c085860501a6068c014410b83fe006428280ff00e6216a07fccc119a22a74641878319ad03c64e189e513d6115c4f740ef80320296282807d876a223a039c5030c1e0b2c3ad86e7003214141da855b112621f44388029062617740d186050e4e2252011c01903fe153c2cc850501960f5c80884f10a063ccc3028023007e) (ReplayFast.packedGroup 6 0x34f43a686cd02ea2cda0d3c3e10e9634f43a686cd00b20e8433c80f5134e05d6118888481c713fc10f81e3038e06c407181a703560f843a5874502e9069e55c8d1b211e2cca0bac17506c222040d1842f044a057c41e80b5054a21cc16682990e1e1c8c0d38fc3093108968358a5515aa423c5d841759a462b1c8478b3881c7087c47281e30362087c1f0874d0d9a071c023823b046210bc1f0874b0e8a1d4c3b3870d0e9a1c1436681a300be023411583a70a16440c7e4823904e20b4c1128495091e038c1908fc10e421bd40ba81470111089619182251f8508ae217805f00fe105c33c8497092a00b40b481d71afe354c11c822a84773b6455c422b865609c41698fc1044b1c846bd86610c3608aa10fc1e3038e06c410ec4b71a05085e0039152842b005425b8cc2842307040d542098be22cba0ffc9a91bf507e625f8a7083eb104480641eb896e2aaa0f4c3e10e9a1b3411b8f6f0112068c8298007137d0796268816306c205f4813909903a9078e0e38ce283c340941b0816d89a2471c0b6417d89a219447b240cf82fa0bcc06741df9c5a017c6bb847f005a1d7433c83d113620e9a0e9c42f029a12ec6b341cb8be22c620e4d15f153d07162f88b16836331946848cdf0362071466f81c7232632a20e3c23710cd071666f8d09037200546a78cc4838734ac6c841c1808201641d58e9b1e861f820dec40707fe24e20dcccdf025a2c9a0d8c2371ef62ab20d7c5f1162506ae26a895c82db0f4c187843b087239ca09ec039046e159482940ff846e1524800823d228226aa07ac107151903760658dda805319fc499802901ba1a046bc893081c31364014c67f126a45546e2802881bb19fc4fb802980522682057c0af1d4102f611f82310d82381205dc0bb19be02f403e867f01ba02ec05e807d1862038426480f481c3274c5ec80e1027e2ddc01b81f6817b01f433f80db09ae227a05dc0ff00fa02ec7b08a22817702ec0d580ff027a06c407683d7017a150c32f836d098205b40d78bc6827b06ac05d807d01fe06c433f8035098204f432f84d9038105b621a816d0f2104f632c90f7006a284c07080391726136432c83d7006a288c23a8bf107ee04f43758384836302ec0d5867f00fa130407f8035191e197c4e380e116e21e0406e8bd281ff02ec0d5807d0cfe135c0dc8035038606c432f84c101fe0d0c0de8c588363130401a8cef18c210bc0a681b11cc23fc43188b930da21bf4887836517e205a487b91bc8387130433f8c47191e0d0c32f80fe837301f433f84d70356130405d80350382197c6778c8f085e197c2608039029a23140e18b2100da2aa47cd8e610ec21b445c986850dfa05640dc816d17e1070e21788e71cc22fc40ac8b92838319fc07f8935068237143e389a11b2a09f20dece691e5106c601c8e9e835701f405d8c22828738b44fa41138c4a19d431383d0817701f433f84d9017503f602f865f097a1d2c0de857d0e8a08e42858d7f09360e9a07ac03907c240e43a6813b0e5a03d205bc1691bf602da07ac3450ded03c61d68a2881bb136451140bb897a227a03ec0f100fa02ec07a80dd006a316c5048a070cfe196411880fd154606ac477834d0226050a07ec231006a33d411f881509f233ca06ec03501ba02ea07ac0f1017603d439491670162070207ac0bb00fa03c401a80fd03861aa401c801502c6196406e867f19aa4174367872f01ea2b040d581431bee229c16381b1056225a4423869e81eb196407a905883871aa465540fd817600d406e807d18c902ee03e8cdf01e200d403e80fd0386156c0d4807d0176319207eccab038e03f40e241c793a6156c0d4819d189907167d28c9e838700e4118905d0da61b3438687670e9a342c2a5823f090a0f8205dc0f100da02ea0e0d0db1f8d06be32f867f006a08c40d741bf97d610d45f44185842e0c7a03ec0f10cfe00d403e867b22aa37143e381ab030a35fc7ea83b3124a249c347890a837b017c25e865f0ea61d2c2be87670e8a142c72183a70776117a0dbc54b047e1b0445741b18cfe1e5c8bd8ff7038a0eb41588615128101f6861807c817703c433f803506ba3fbc0ce84f90f8e17f471683b5017506be4d18900835719ec3e3818511a101f6076803501e201f425e85db13ba0f843a686cd0356329407089b716f906ae1f0874d0d9a0054640805f13ba156c0d4906b16fa0a9476c8a9321ba37dc83b87aa80fb00d403e8ce4833b3fbc127824b208e3a8203ec0f11276182401a8c4f00da411c27c831f00f903c633f80f08297156c0d48022826b09744374131806a2cb207fc93522aa243207ec6c10e9903d605e83f7113503c6304802281db00d467240dd8cfe196405e816306ba43e43128ecb128101563c680550d261a2c49f40558f1a246434389148047008c32c805481a3324467e84ed1645033e0aa81348177242c49286891251029e81c87871752051c5a5402389f2008a052ccbf191e350459040298cf619d415785b90c1d008e87b8505019e008c2e085fd0bfe02941eb80bd02c6226c23d8fbf00521ce40e59108814b14142ad80ed014a03c444689c712da35044dd4023819e140c282803500460f5c05e81631136268c1e78ee11c320ec4014834d014a03fc07440298a0a0ec401a851f063625040f081aa8047033c28280ed014a03741a680bb01ea)) (q (ReplayFast.packedGroup 6 0x3d6c3b790008047005463c40098046002409e80351dd62cbc63581c31a2d04f609e8009006a062406e815704d106260ab813d0012008c3cf83df0e9a1b34396818911fe0dfc5af8fe11895062675c83df0e9a1b346248c631fb62f220abc009006a062406e81568313008c004813d0ab606a40ab81dd006a06220eec059040a133c12141899dd639340c484cf07be1d343668c9b1f0e0004042813b0c9e0d8418d80830d6d06263548b2c82af04f400480350d52019a004c15718ce055c004813d004631ac7758af704d226f402c820503120a2c69a8c6883132d8c89a8c4882af002409e80230312086c23580cd1a2a0eac02c83a1084a35bc285812f040a3bac1458de904c20774842815715aa084459b41578082344c1208805005a44bc0ab87b28437008c77585f1165e008c09e8009031217c47758209043635bc2858ad104222cb210dc059040a3bac4b7828a842300dc2374209802a3bac58741dd8a32086c69d8d90831304f40c48209193234540ee8d02841304f4011919b1dd608ea0c4c0090312279c64c4189801204f478c86f2830705fc8c6400980460024104899318c604f40118209001231ac6338107099e0d840af81cf0312060c0b491c7137a3ae477582b5002a2bcc5e2823500050826011800918d604f41048eeb020e133c0af8361039e05a47268af1189619444bd8def239908262258107099e057c1b081cf0312471c4de803d04d20a7435b864b054a3d12004c13d004608440048d151dd6082215cc359069a0b22004c99302be17a408384cf06c2471c0e781830312005400482b9056a333a15cc015020e133c0af8361039e06240c191c7132617a415a8eeb056f17c45884009820e133c0af8361039e06240c191c70bd2002415a80cc8013041c267815f06c2073c0c4818302d2471c2f48eb91dd6002415ac059075636443b183a109521782004c015046e2c3c00a82ad0007051c1a380030011084601182111a2a0ad4108c4cf04210ad678c8c9c855b2b6c2f88be485530e848428886827b04f462b4243875a103c1219082853b00f408381cf03061d8c04180d70bca3d1214dc2bd1d5d04f6011813d1dd609dc58b4243884a107c289824284ef00d413b42438a320d54121866c85332e241fc8c84852f070c647413d827a315a14ac3d31d21084e1b084cf0425048e7758af51d722f1c21981228517133c1d5828b00c6041c69d812f078d048e028810702be073c0b4812300063bfa147c0410756265a145cd750cd2016426783ab1b220e8403185e1084a0d52108c361042104f667380231dd604f458b428186c23ae41528dca827b04f413bc1c319c9084e0bf815503a104f609e802306c225ec3288cdc827b008c33484cf042635d41b086b512f61784318864b11ba3644671813d1909084e7388eeb04262c7c65e8bef028e3ada109c5f11dd62c5a108c10704ed072e67681cb18b1052e00a8cc280cf0054664402382fa14140be82110046019c0a58c6b1892156c0d4821309a2058c27a421398ca014c6318ec304262d8a0a5c17d0ab608440d4802300ce0a0400a814b18f10a0602983ad1c5a45aa0a5c039233a0842033c02322ca019a011c17d0296008c63584d11ec63122011c21102fa052c01a80231602098e0e18c9a804705f42ad81a9004613447b1414b829631ac0be8c4918c6375c7878b62829705f401a814b164e070c685414b842205f40a5826316e630346494263806a2c046498c9b048217b40a98bd4829708440be803502963c3c1318f5f03862c92131cb9f1d863412108c21109f205f2108c17d042203b401a805319c200fc8b290f1076232d42929128842305f41088c56838709042a582310d821e5436c81c284232c5c01a8ce509da32120f2c01518fa31ec0d8cc0d16dd067e0ad819e82fb05f40718c6682fb05f40d8826301c6084413481e518120a047e48797067606ac143810f04e220ca143c1651d390a0653e85df15ed0846071826302fa12c4108826882fb05f413180e304d9085e2a48217235d07968d38c4882fb06c413180e318d6182414081e509a20d8432886b31c1e05f4813826922ca17940b182871366103c041831a850f00f408381cf067e0a1c3b180f3081d0a1e0418613240236ca0f2c3610ca2383c0b184d109d60792140c4b104d20eac02c8e0b183e318a13cc4b720ce41ac3a6811f167909de0af81d484eb0d1c0508cfe84e3302453e80fb16c509b611a8f7b14f909ae30083a484d300546294267802a03c4629426398ae038e07191a7038e326212cc50b0ec9093e6088ff517a9091e71689c2847717c4580422b846e3dba038c03f00e2078e89780e683c312fc608418d8152461c0c641dd807246c47ee419f9cb635a4898819e838700046ac4007896e10bc8338bf90e9a001c7ac40e381c6071c0f180cd802a331a064c059019203340e140e381c607740e381c11a2a38ec1e9830e83bb13fc0f081e3038e038c0d8846b044a227c26c81dd07c21d2c69e8c35155e3cdc59541dd808e1f3c0ee81df80be3fdc8bc91631cf1077602f89590f2e38b402385070f9e0f4c04d846709e61d740ef8f67005607741fa886710ae432c136835b1101089625f8c3483c3071c07181e11a29038e0f181ab01c6078c0e3846b0362340c25b821fa0d60f843a68d4f0756069c36081758e96) (ReplayFast.packedGroup 6 0xc01a800900fa00a4304800f1a9e0eac6b7858300c6028c0038d09043a13ec0d3400793e2001c0dc40a3875601641d0867900820324073400f800600548cf8003006a003c06685f10411003e0018035001e00540518ccf19a62e1c10e906a8147000c00a81af042a07a2007c00900fa0d84083815f054a26440078fcb023202b42e08dca801f0024014807d00060054083815f054a035c1fb80f50156283c4c880350c120ab400784cf0cd23a6412f83cb01fd003e00a800f199e334c0a38750801f09040a381f28007003c01480031a9e32d2001cc57001200a4051800f001201f4014803500060f4c1878e3b01d9000e01a800f001201f40148609000639c4334812300c7018c0524123846232f465b8be1028e03c64ea80888007337c014800f006a08c430480f1162e17c4676800317dd03c60208cb500b20eac1d080c90cf2039e85480e681db2c342f88cbc801f315c0078009012b16ac2828028801f0254029800900fa0d8400781630ca2409c2688d7703aa4264406409586de0e4c004807d0052025407680f118b62f1c0978c590866048c6308d4d0f8a45b2091c029025e31642678361024504be1e98d6a824700d462f836f028e10cc0918b61006e044e7ad86cb213903c6089839301e22c74590850f0f8a097428f823111d103c6004811304ee16aa076c095001201f401482130a82316c00780a38a0a16aa04acc57001201f408985ab01e23c3c0768be717121e1c0518095162d044e004807d0052182400783d3204e0c3c1fe83cb087603fe6a88e7281e3002403e80290a8214142d58c57001f03c4775800f14120462007c0f11bee05a40298d77047200d41188fe71dd60dbc0df811914222814007899a81e300d40e28ce2800705c400140d18bfa2032064c3ab00b20e8433c80811a55018e02c83ab020e367410283a100c6133c6f284251b56122c1aa83cd1d2a03240e740a5875601641d08425025e37a40684029814a03c4014826681e303c40148c4881e300a4726800900fa03c401a81131e1e31646eb8b6081e300e462f8549046a1dca052cc57005300a48b280a501e2005412381190d523202078c0a5190900a6052802902ae005407880fe805300a4004807d02ea054c2d54175814a00d411d8c9882af029457f8297014a055c57f4153806a044a052d1a709f202948d3803522ca014c01f88f521e102968c980a482270f5c32684d10c121e7c832830f205a3ac421d84390d6217f483640d180b2081401f81e2814b00a4004815304ba029459082310f8a05d40d883d70b4203443cf87f91636044c32f88ea836300242d690d7204d05d603e85ab09a219341eb90bf02c63c3c56788b8814b054c01480a501e20164004860900fa16ac1eb830f040a3e82052c15309da02920a9c029046200240a98d75236601f20a9cb171a8232d207fcafd0be2070c64c8035190100a6014817501fe054c00a916518f5054e0ba916501fe05d47758029001206dc0a98015036231f20dbc02902ea03fc7758bc303c905d607f8b0102ea03fc1314189802a2dbc8468c8282eb03fc58080ff02af00d42f88c9881ff464c01440ad8d421a8a038cf130cf239e2014c029015a321c0388eeb191203fc01a81b7191d03fe004867f00fa054c5b88c8d046e055a038c0ad15fe01c40568aff190e00a4646863501fd055e14c8188815b0024014867f00fa02b40a9867f1dd6134c4b2840d0f36225a0a9c053007a041c29f40ad815a0024014867f09f201f2076c0350f8a08f459040ad8396338c0148237007218d470e407d8b6200d42d7402980523212038c035052d00a60048029234e16846734029805208c4038879b0d7501c68d3803521b2172c1d891451f9100a60148ce509da2c5a014c0352341002601485050052002403e879f00e231240048029006a01c433f80ad0af6318c634854b20d626345b18153179102b662b807180e21414014407180e200a401a800900fa3bac12e913f2326326a038c029001201f4775807103862c5a038c0ed005300a4633802908d6055c00481c71a9e0eac05681751e862cac03886a5136e2e72038c059097a34241d084250386344c6a1807082eb055c0e380291a9e2cac004802902ae071c056846b040607741f08d4f0422070c0ba42118cfe0eac27f8059074210941028d4f00c601c415c82af0ce618545134203801200a4056815708d6071c0ee821f1a0507762618d02838f02b401480cc815b338c014c1570052071c4de80ad07a63a541d580591d36399c06582030742180c6c98d431a7502b605681c704d102b60e38c568053002401481dd001219fc0ab88a9015a01641d58e671c16090a056c02904d202b20eec63518c502b662b802982ae002433f821b09fe077431886351ae600a46a789f08053002433f84ff0422090477584d3005202b42ff81188483005415b41dd801219fc0ab81dd00b20eac7338e0b048622a20eec0090cfe086c10881dd002a0902121c3ab00b2090c74a83c50a0e34ac1d0865b0cf2217c3118f46848717ac08b865a848303fc587421b8012472c004867f0466086c775896509a623ea10dc0ff162d0846261814a83bb3bac6d441359bde04d20abc1dd189239340ab41dd838e32648c981568313053c31a8e750fa21b441dd91d682af315c67185f1190a088458b413d885e)))) (q (q (q (ReplayFast.packedGroup 6 0x259c5ac87e90312295a07ac60902a605dc5588a39155e067407a8235034e1d341f084c314c22acc21987690b3e1b2c3ff8f5a834f047c530419d955e2ab4833874d0d9a085a0c4c0df14d105de01a8ab082eb28fc53a87e914cd0566903862082af131453841538a0a2abc69a8a38828712dc556410792c6037a07fc43102ed03de69e8249213e3b52057ca7516b22952034c043015e01a204ac62b012902be07b80ff015e18240ab84c50c1202bc07f80f70286041c2ba844b02a5055e083879703220f7c2638bb882a7017c7e4879721be092c3a181671076127c0ab41438e6e02bc07f80f70c12041c716807f02863e7c61a4143889613bc09240f78c1202bc07f810701ee08043cb816902a630c207bc609015e03fc083844b09aa116c02f807f0aea1e5c079810f106218e41ea84f701ee050c22940f788961824083845b09aa38b402f90e106ae21fc3cb818b1f92092c4ac807f0aea13dc1ef874d01ee055e819852f074d03de225845b09aa1f2c2ba842705e216f42e483e91d9e19f444b8543114a1c5c3c98451114206ac451869b0c1903ce02f89590f2e01fc022914f005a03dc22980f302ad03de0ac818b01ed041e824831f0566112c2ba8bb71f92017c61e8137030a109c2e685c90f2e0bc403f839302ea156c2ac83d107121d947e88529020d061602f807f20660e9c1d48fd111b626c42e685c707a202cc1c5802c82eb112c2ba9049063e2edc02f8c3d1f9204dc3cb8169082e14146848bf7089e2e7209bc2b10566017c716807f02be0a846ef812301ae40cc1d38387075204da091cddf024504de7e889b1026d048e0228679084e00b420082a3207503de02f874901ee048c0abd033074e0ea446d4153a0ce1d4c3a587670e8a15e420b80ec81f703ec4d24143858603cc1d38521151e04da092c3d506f60d3c7128e76824701146c28401084d04862008d5e81ff1cdc07f41078a8a00c411a91af1356276436986cb0d9a18dc31986a70ece1af43a685f705120f84833844d00260dcc1b8822911621c7c3a082450f4e1db416a85110aed03fe282844b07be1d343a586cd1a7a25ac72c8eab15c625d406f86da815f048430480ae8193377c82840af8e6e0324057850501fd02be1ef874d0d9a396409d835d002a112c0bd8d6d03a2134c0578505020d02be0aa835d039a05ec8de8e7f02120f041e582f3015e20044f94121819a005408ccd35161d033628280cc820f00546058b8681ff00545f280a9898e0f7a034c043015203fc0348f9f186d03fe0549087008602a403480c99f3e0a9a034c609019201a2053c5a3030901a603f8015028601a4033805f20921e5c18f8bb7187a05a40c080a7180210cc4d6823504ea2eb2053c20b0062112c25b9039014e04ec489907c80d303fc82480690a0a3482034cbb720ce30343a686cd12d630140348b4a81ff00542828cda81db12dc24b40c99cae01241298227210102a602180a901921cdc27040e781fe039a064c0c90e6e00d40d18107006a03b4018804b1a12287c7808c0d17ee037c5ce40ed806a39c45fb80310096051c4b58eff0d9605a469e8f9501d9041e50c8a1d1a2a00c42618fa51f2e41ac10c40e787520e7c07340ff8b3a0ea47468515073e107c208858d0cde391207ac17f0886429c6f880ef92fa02c473940ed8b3e2ed2054c7370151039e2ce83a9040e07d2064c7371f3e0322068c035198d032661b80ad806a30d2054cb2d006a2caa051c42f1535006e6c68fcf0162006c17b895480d30c7c1b1820b02120a8c75382848087028c30480431f3e2a22021c0c9008629b45738069107e306a034c0d114d9010e87d835d0c622964177804300d2296c0a380a9152200d47878a93152a152c6668fa48153152411a870280d301a41ef874d0e961b3469e896b0159010e00a844b1d7242e40218c7d07ee0e62034d0fb06ba2964311844b0f5a01a410784f909fa47bc32d40438086020485c80a922120bcc73c85b71bbd01a61ae8a5905de057c05a80e7006a076c0fd803100d21cdc58440e793b6275c5858bdd028e25ac3658d3d1cc603bc1118d9e819300540648a6d150a43ec1ae8a590c46039a064c031019203b407a84f909ce306207ac2a700be15d4018804307be1d343668329024a236c43c40ed889643ec1ae8a590c46039c076820f0be6204486040ed802a0ed48f28f1f18fd039e5db87ad1f91032600a80c91836034601a87371831032612390fb06ba032452c8f710c461eb47e48c808147028c5ac8b72814b34f47558b008147182405180a481932edc0bd8daf190102966058b7b0e6e2922051c44b01a2028c43d80c88147028c052814f159a20fc52440d1806a302c5be40c99c6629b2052cc0b014902b652d8eab15b1029656681211491028e1ae801500fe091c0ce85a503120c7c157829f0ada15ac2b38313072a025631683d080c700d464d400f854a42e40ac800f0b7e102c76082f30caa0c62007c2a50de1002633f859b02f9001e0b18437179613346f686568007000c27f80288007002404a8003001201f40148609006a003c00380a500b20eac1d08d6f0b06018c33c80a301ea02b4631827918c902b66388b6b181a31ca052c009005201f4007800704d2000a007c3610c120f4c3289027061e13441e5843b001e014c08c80d11aed003e1fe80fe800f) (ReplayFast.packedGroup 6 0xf7c3a680e712c60292073cba5034d02a63048043000e2aac0548505155e039c51c81071561039e0738a3920920612073c155147102a6003811d000e02a206fc1f9155902a669a8ab080e3056c0ff406987be069c3a6406183d62ad2011c0351a05007e23180ec800f007c00a8c790046421c003401f8046001c00a80350086182400f8069198e018403882a704a600540a58305015205a466280fb170502a6182801523d901c61538015198a25345f14061802a01840c88071198501860a5807f12b6150c21b803500c101c621b8df11ed101a630480430046001c00f8737006a094c6bf807100d238b41ee874d0d9a396405480e70fca037c1828b9c81bf037c2a640e7827638b402f807f006a30fc1e9843d0d2a15542838b4501e6465423b40a98276179c3c380a9246a2d6a054ce2d00be011420282871c62361409583310156405c32b831680e305a4716807f006a02b468183d308c639cc090841f0c7219240ce84c91a2901867bd83df0e9a1b340da8e59027604cc460401f802a00d484382831cae0edc00b801f199e27cc234401f9cae005c6d7817b01360a0c843801502960f4c3f3839108060ff46c4801f1c2e26143c38724800f008c00380351e4d001e0118043000e005401a8152800f00d400387371655001e00380350e6e069461a40078c1200d40308737165600d407380070062011c50f835d02c6029405380a91ae6020421e817920b601c490f82c9055603e48c140a786ba167c0b640a59dfa191c87d4061806a1cdc681401f9f9636bc1e9825300fe1a5472085950b3e129a003c3d3086e264c2668ded02c642c41fe8977000e007c28d901712060e8a011c0430c12048c0528c93014e008c64d8181002a091c1dc8765206606241eb81ab0cb230440d7843d02ba018437741af806232549258bd483570f5c03f843706f60f442a889b11afe046c0cb4189831206060bb83b90301029e64d84f9014e062664c82011821029e00a80a70e6e13e463f40a7814e3c9a0c0c31f0eca40cc15982b11d9905de0b1835d099a3e42052c1231936048c1ef80a50e95048e0918505002a054e1ef874d0d9a470466341238246010c30481530e6e05dc0d58505006206141e98e2d00be01fc03483dd0d8e1d343668e5902760624023877b118210f46c08695031606041d384e30ab20e344e8418980be01142028d8503120e9c6948d7e831301142028d851c6206241d341ab82ee06ac01890491c5a01fc1ef8f790e9a1b3472c8e5f118206446c04197886e065a0d5c3d300fe10dc34a8e2d1f1a154421b8e2d00be01fc7e4879713620e9c0cbc41f093e3b5c329847482ef38b403f83a917e613dc3b290330d2a144c0cb8176833b30d44d28b9c832f01fc7168bf30d2a0ea43b285130a3240cc27b81551ca60f4c21285590c3e065c0188c35173a34540a481f6832f169c26583530cd903ee25f80fa83130a6c8a7418580be01fc18f8fc90f2e0acc0c08d29074d0606178875682ef15642e48a5e82ab0ea43b2851300fe38b45f986952066412418f82b3132a15620a9c7370a0a340a091c737024504ce1e9840520aa11f2092c60304d5048e28283df0e9634f46898eab165503f6758846d0c9e0c5a079c47d040a1d72054cbf716562e7469b8d0880d308946844043808629f4021826900d2010c6244069808602a403440ed824239ca054c0fd02a602a402f8fc90f2e05a407690df07c6112c3a686cd0d563962076c15308961354079874b0e8a03b420b83a70b0a227a076c0ed18c903f682480a901fa00d4079874d0d9a00c47f091af16d503f67e480a904aa095c3cc803500be38b403f844b0c121e5c53981810246405c1d38fd302fa19fc2618da8815313fc05440f3a0ce3192054c0a901fa03cc0a9805f08961e5c0aa8121024a16ac44f8b47026505560b38743021e09c441541258f2e017c716807f0896182409282f1026745e41d340fd80be437c079c0a90896209407984d5021e09c441840a9889602a409980fd030a017c8b9855b0b5638b4304812102aa31ac31a8fa50e9a06d46cd415582aa190c739415586c2133c0af86b30cce0cf414040fd8ab616ac0be84c30cfe112c63484d307c203f440d874b22862f32099c0a90ab616ac02f844b02f63b1409984431d723d1c4be9123056225840bb8c6b0cee18548ea88a6826705ec02f8ec50ab616ac225817d0cfe130c31a818902aa3d2c0998fd10b761e120c4c67f09a624ca054cbb70a0a02a45e7418587be1d343668e5912be25ac59e418381fa05f20bbc4cf030504ce02f83a70cf2109c222813280d3010c0344175806a319a0a9c4c5181101a60348137806a1cdc633406998d220fc57b404380d2010c05740f58ede366a057c015152d010e0218069015e421c0218069015e182455880f50a0a2abc083c20114e103d62259049063e2edc7e48797056605a407a8185082e041c52b8ac1089e29a2083d049176e1e5c0b4844b063e03d47e482b3030a105c2828107047201fc21382f1026e17242e687530ab21d9c1e891710712096209bd04902860f6a083cabf14ce113c52a40f59f92017c61e8bb7063e412409b40af82a605dc07a8189015e112c08389230a9208d47e2808917721b2c21987b8820f08d47e2894b01be219c522859f032e41aa057c175020e02ba0c4ca4114ee)) (q (ReplayFast.packedGroup 6 0xa60038062803701fc002803f0006008c01a802901a6077a003c6a91c9a001c6248e4d003500a6002803f00fe008c2ad81a9006a03ec0ef401b800a01b407580019c9a008c06681c3000a000400d82668003393400d8111000202dc07e802901ed04460468023006a001c6f740b780460f5c046801b0002068c01a8007022237bc09a83df00fa1d2c014864d1a7a04ec0498f6b016d044601183d7011a006c0008035000e37bc09a807d0c9a0f7c3a580291a7a04ec0a480931ed605bc5bb401b9c9a000400d80fd01ee092401440fd8346008c2ad81a9000e00140a6884f10f6273c00740f78002001c3ba8c9280531d343a586cd1a7a3574042401b80360f7c011874d0e961c1469e854b04920244005822f0cb20594790401b804613c41ef8023000a0834000855b0352001c3a6874b0d9a34f43f2898305f205a40b5816f167e006c5bb40019c9a001c608802900020f7a014ce4d000e046407b8c9307be1d2c0888d3d000e00140148023006a13e410680ed1ae60f5c569835d02c6196407e8239205a216c8e68eef172e27840b48bdf1e7e3fb208cc023000a001c01484f9041a046207bc00719261e7c01140ed8b4a3e2206fc023006a2bb2066c03501bd005600a811d0045032e090802280c7001c03180228037057400d4023a41a008a063c2a513c6059458340238046001c64c40238ed6031c01180eb019a001c00a8247000a014c03f80cb01da2dcc3528005007e09940018237000e4254127818d192503b6003800504ca000c07b8c9301da2dcc8cb89d5049d032e56180cc818f001c011800501d601b462440238be23934065876b000a031c003811f000a08340918007046a3f146498f79006e008c5b94123818e001c608800500b2001c8508a2b16e5047e6ba8b02818f1dac0634119800e470c00240cd800a09940664111800e325207fc0031811033600180cc81ef001c6dd40eb800e2c0206fc007193503360038c108197001c62440c7802a001c63c402f857e0b0c75782ba804705940ed4007805e031c6178005000e032c01180351a4d031e0038035000a037c0658003186900be065800501be000c0178007006a031c06680eb1a0503360658023000a037c0018007006a070459940cb800a032c6a780cc81d701641d58125008211a2066c0050196037c0018023038203340758ff3164903ae00280df0006008c57540cd800a032c06f80030382008c5728b3115f1032e00280df00060a9c07b8ff3002a330c066807f01be00540028003054e00bc4f480cb05be02a45c140cb81be00540028003054e001c06580ff199502a60b280a8819b00540118b0e815b06447798ae08047001406680df0006001c0e080ad022203ac6178022815b037c0028003000e03ac0564111800e037c0758174819b03ac06640ff87a61292075c08d000a037c00180eb01fe07040888ff313e1044607f800501be000c0e0811101be318a088cb3101d503fe06f8015025a314a07bc01501be314a075c00501be000c2f88c0881bf00143c580c681a3057488340c7802a001c2af80d0817b01641d583a101d635bc28d812507a63d0c2838e9502222d140139092814f167c1b48669099e3a1a033c20d09fe010456980a704a209346b980c7236d001e0038066810f3d0c6c884f30179019e0338015010d034e0298099032a35dc70d8ef904b5032e25f8cc4810f141404340bd87563fe471f82b10a4235ba043c007198e021c0038c53000a000c15382351b622b7c0d980bc814b058c1ae8ad3218216a426890c5025e15040d04087800e331c003800500da0462030c0cb1d29013e11c8ad280031d2c69e874d0e0a1b342a5824901ee0be4048800b00020034027822f128603fa021d0b320f9001e1478005800a010c0998a88800b055400a8133152e055c05281a300c2037c810844b0086001c0a18237010e00141ef874d0e0a06d411b8f6f0a92047c06940df8086001c0f9814280c3055c09980611556010c0038fc90472048c0ab80a5028608dc09984c302b62acc0448e091c290296091802f01be04ac28380a481a7034c11681511b35055e0a183e10e9a1c143668fc90472034a0aac043000e050c2f881568247048c0aa415b8266051c0a791dc82a712bc21f815282af04cc51c40df8266037a095c133025505560998ab082a71104739414b93620f420a1c133155e141401a8043000e1aa45494137808e141c02f8e2d00fe16142c083a70d2a19e48c3875c8267010c320800681db078464a40438086468c076412b82ae2aaa021c03500862ac4091c6a901d9048601a8c36823b00d46644043a326010a083c59d1ca901860a1806081f710dc1eb807f07a21544716879700be45e47978197074d03b6726800681cf00d490640af806a488a021cb5d000f001c53e80071892010c003813681530f4c7a840a59c5a017c1e9807f1f6e3f246cc858913f9010e0038043002a1cdc2828c548087001c05280430a0a13fc39b80a918ea16ac639818307bd02a627f8e2d00be141c03f8609086e3f2434a89b1074e107c7708c66814b001c052803504da319a052c00715ee001c41f8c6880d3058c8584043800e010c631400780d2001c5444069800e02bc00380430c1202a455580a5006a2abc5158035149a01c40348aae814b2aac01a80a5149a28ac55740a5806a) (ReplayFast.packedGroup 6 0x151411a87d1002a15d404680a4801b069c00981548003018c001804b041a06e43b581a70c120df427c80ed026200041eb802f0762016472e80f90492004401581d91a760d442a5827b06763fb40e0863f001a0fdc03481888023016472e83d7007e18240f3850309e20044035865902c603ca017c6091a8e03a471e827b0cb24852000c03f002a053c000807b1a9600ea000c01506fa02d4000840d007e13e40dc80e7006e02341d884291cde01640c487311cba00bc37280f9018218fc281810d03823b84040899d0ada0562025c0e702a900e6001803902a1010e0148155004a012c02181a700ae080400240578a8a01b430481b902ee06243b58181046a015c0698bc106de055c51281c102f6360202bc1770312182418f8bb70f2e07040b48e5102ae0a840848405205d010e282802502aa015c036803301a613e4002818107721d94842804323e2055a02bc04b004a01b4031860902aa13e408e817706ba19640b181890636104c14f8131063e1b0c069404b804a0554025800500ae08040d340578096001400a814d0a0a3bd40c0404b804a0054036806302aa015c0d3876b0302019c02580d300de021e27f811c80971dac0c08047046a01b403180310c120c7c5db820b053e07040f381d70095015e00a802500da018c304815509f20474033873b01a6015c28283b880cf10bc21981891e92070202bc31f1f921d9429690468097051c219909d0da61b2c35e8a6f1ea6445c0694025800e0554012855b046e469c0c0804b00ae023c03384ff023a08fc360870b0ef209bc89981fb010e034a047c3d3000e08dc2a28003099a018c01889ab0c62058c38d4057804a001c11b8155002a015c00291a52129015e00382370006015a025c0250ab6469c0c0800702aa0624025800509fe16ac071867f0cbe13040704067846e015e03191a51bfd012e01280070006018c4ea8dfe804b0094013c505034d009600390d50301007e0fa801383e608d40098027003e018c00a80311be61b4c35380250312366c0f2863111c604c2012c2351be61b4c35e86a70d9604b409585491b3618cc31b80248027009c0fb8609003e06e403182350a92012c6f986d30d961a9c35e8d3d002606242668437052a0ff404781690f3a01463378e7280271cd469e8063009606e40fb850707a6393c81881690382463c040843d1fda0bbc058822d1ece004c06986b909220e5a013c01f03ee015c3c580d306de009c00a80510312029c098817f01ea055c2198eb90381014600a836f085e03d40f18130804f06e43048066804b34f4018804b1cca3c04727801306e60dc40b985b50459007e0f9802700c6007c00a823500620794098859f10cd007e0028063009608d46f986cb1a7a3c0c0c48609037207dc02383d300a22f041828405003e0704012801102d605c406c405180c6001475e8156804f152411a800503ee014400a90950d96028c0c480bd033e083430481b903ee118483e81c1004e2bec00f80d2833f08d484a86d11aca1b4c35383c3041a06e41528e6d20fa0e3c0d981f91b8604c205ec015041a055c01b81e50262167c8f58005002a08d484a86cb1a7a07dc11c8d450f16034a028c0050c1206e40fb8507017a034c0288afb0382067c6ab8305082e055c79c8396833f10f400281f7011a062469f8157080a067a07bc0b701ee05fc06f41f99c520eec31a856283ef039c0c041f5806a069a0f9c5f1000d03d67ad863501e907ae0a68fbc82ff152411a87d0814b000c10684ff0149015e02b8002819f05fc30480ce83d3000c0c241e58a9208d431a89aa83c7167c106850882cb057c72441039fca0f4205fc6e3017d031e385826e80e301c45e0401d82ca0074152915b080e3b4483b8103018d05c66f087b0817b083405e8d90829305240ed415984fe0a141978158801b05c41de8edf001a3a2a09bc609026d003e282800e83c300d400440e384ca038a038cba500e1077e222904a83bb100c5a241b385261c1a077c04708d1033e22180ef214d00e601c8d3103650186020805900c20eac1e283c11cd6033c154400180021e6a0e4c0010391076e000861883ab000422e41cf8002457a0e6c0011415072e000899a838f000450841c5800228120e0c00117cd06fe0008a128373000450041b7800226ba0dac00119f106ce0008aa68363000465e41af800230aa0d5c001172106a60008c5e834f000467141a5800231620d0c001137506760008cec832f00045014195800233aa0c6c00119d106260008cde830b00045514183800231da0c0c001190905e60008b8a82eb00045ca416f800226220b6c00116a1056e0008b6082af00045c44155800233920a8c0011551050e0008bec826b0004616413380023092098c00119cd04b600089fa825700044ff412580022fba091c001133104860008be8823f00045f0411d8002338208cc00119f504460008a0c81fb000465f40fb800232e207bc001170103ae0008cba81bf000465b40d3800232d2066c00118a1032e00089e4816f0004660406380022a7a01cc00114f500a60008b168047422439e86df1e99006e02c90a0802b000466e40078002315a002cc230003001c0008029002a008c01a800500da018c01c80df18d2434c1f1401580020054002806d0035018e00280030195005600380148003001c00081310045))) (q (q (ReplayFast.packedGroup 6 0x1b2c0c087610c620d7c51b85491de2034c3cc8d7f0106432200ec0010092004c02c83d300da015c304859f04a63c3401280511ed2004c02f8d7f0c7a007202cc1810ed6013202bc01302f636bc000405180260acc15f818b01c9013e0098df901c900ce009802f006617e40df404d83ea0002011c01102ce012c00c871100250066009801902ba35b200cc0130022110c0568035009606446f88291003e008c00c8797076e218a00cd1a7030200641f491bd022e39ca011c013006a012c0088191013a110c05691a7030237c41488799141e06ec09d804d0046004c30581931e61013600980110096064422180ad006a469c0c08799141e06ec09c8307009a262c26d859b1f461aba026c0130022110c056804b006a469c0c08799141e06ec09d86690045012e0098001032236ba024c07f0025010e08082b88083025417d403b846208fc36080c68023004c0088000807313fc614401180823e4c01080110072429c01d40399f26016c02f81871b5638040214011807213fc0088f75078243f470a83c31f26016c02e8017004201f40cc86090592377c0b240119dd63e4c00b805f007222f400890fd00fe0f442aa84ff076e0e443048e76802310fc45e80391eea004430481a11ce50046775804100c600d421f88bd00723e4c02f8049002207140cb819d01be37d47228194809300d421f8eb90246047c09281cb1bea39140a140119dd6018c0188f930092250c367869d002207f46e74011806a10fc45e80390022071c2358e450369004677580630062250c36986a7087e22f401c8237002206e43048e448087133c7c14011839a04447478011023101067ba807f0702469c0c087ed1f26016c02f83d31bb201a201ec015028e070201dc539004704c40fa80150c6a008a01ccf75006a469c0c04037826218d40fa4023846a0d9c6cd40038046000a016c1e900460612015c065021d00a67a5809708a6273409481ef0059009e19e8348804701b4009400d80c6004c03f801b0046000401a822103aa0604014800d03720092006c157002a00d401381a3029200343688d65003600a41fb90ef0036045c50b8013006a07540c48443023602b2014c01b07ee06e401c801502ae07047f084331b9a00dc014400d80563f840064039802600d41108181004e075403f801b12ee055c0fa8189038208dc370402583ba0f4c2aa84868047018c009806d0046000401a801f8462007a011c063002601b40128039096a018c009801b07ee01b42028001002a001c30e81f5029a42544b8907b0da61b4409881c10d7a3594334843308ca18c4009907b0382014c00d8405000206e40fa80150812100403f803d1052008c050834702d2054a01cc00100c6004c00d806d006a08840c08405007241ec01d81a5033a04847fa86d30d4e352201dc01b002600d411081810812014c03f803d105210041fb84050076385c822842d071e0f4201dc1c5039610cc822403980c6006c1fb8013006a08840c08405002a074c0c4402f9c5a032a015c08b212a00dc0bc40258302088401a802480533ff436781ad017d008e8c3802d0ba6075c5de810a8037004c00c8001006a08840c04019810e141400d80130bea01b40018019026606940e2800d033a44643bb86d501123fd40a4846102410066282801300da006407f81a9029a08d42a483c8803314140d38019002601b400181eb046603c200cc5050002010c00980190072008c2fa807f1e2a00a421581df0a0e0e245944029a006004a00cc04107220f0c01c8013000213fc28280230bea01b40018053005201f401d80430056027c00c85950856381c332819b03be39ca015c5050002004c03680030046010c02985f500363cc46ea802b034e08cc01780f08087004c0368003038e06dc0d091191a66211201dc01300da13fc020800300a601fc0f684e51b8201e490b80c520ed00a6029802909e617d4020807f20223774026912f00f2237c0a0852703e2485c04f80ab00a2453a01ccd4f002500be0a781da8057004c03680ff0352056c0a68724800300040214029808214f42f188dd00f1009e009806d000d008e00080430046064c00940238036004c036800309aa001c002861d03ea08cc432401d8ca23d3c4e5819a8037004c0368007002601b40128035034e004c2fa807f037244643bb86d5015208ac0ab4013800200a2008c09b030e133c7e580c8801f000401a8042801b08dc0ce400b81aa1c2406b4001801600340008d3509f2069a000c0110a96004c304800102ae06e4106801b000a34d40d384f1003a00540078a5d0381007e11a81a8802700340e180068017018c00680130a0a060444c800c8003008c0c080011bae0052000c001000a1f943658d3d0da61af400f81550492152c0488093001605a40b5822f03820bbc0684023801a34d40134001803e0554124800d0002004e69a81a6801b007c0aa4001800200342828180801b00dc6cf86d70db21b3439680b91fb10006031800d006a055400680350002060406e84f70023034c011811c801b000400685750072069c0c08063002204c40dc85450c1215d405a8013002a13fc030802b01a61de41b783771eee10bc0e080cf031100ae0dc86090aea02d408e806101a6013c4f6401386d218241e9816309a24314813812f061e19440e884eb213210ec7d386b08023) (ReplayFast.packedGroup 6 0x5140e040078012005402680070c6a05fc11b8971003e152402440098012002c001802b001e0154416400f80760012004c00f002e000400480390035002600d804700da00a4018850707a60044005800f00f613fc04e8091012a19fc6b98027001219e41cd858d0a86017c47e890111ae1a0400980490369002603d8009005e16243ae806a806301bc00dc00b000218240dc84ff00a60242005c03f001e005c005805107a60e3400d400b80ae0f4c1c8803100660ff4005805511ed002e00580450006009402e85410166017a02bc00f09fe005a02ac00704660132020c59b036a01040d8405380ca0eda019c03300c500c6018806280a30eac0314045820a018a01fc03f00c5009602880628037006c0124043902a001a020cebb000d00ee00181ce806f37d4003403380a201d2018c05100ed00b6008802c805f00e480b4021800605e200fc00302d900760018156802707f4003400980720e9a001c00901a6003c90681810006023c00040038012034c007800300de08e400f8007102a0472001c003001700340024003801e48340c08001001200bc0228003011200740af802100ae01546ef800b070e004c8848040802700240178003008a022400980010042015402b8ddf02be002c200801d070e102470b80110126028c0218ad6804301bc001401d808a000c044800100220024017807f00de19e402b80708007003c00f800300c600c400480eb00a606c40fe905d04e63b1c36986cf068218c435e869d02be0a946e791570629004e004802f00261824029801d00b648341eb8021006602840088161006e134470f809707721374045403780b6483402e80bb01190086009801d00b64834004803700a50076009800900a600bc02c4013803a003403280131eae00740068009002603ac0fe8183241a00d401d80fc802700740d1800d00ca01841eb8021006a01bc0348009005e01143f384050112019c04c801280c300740d18039010601a4004802f241a0604022808901020a1a01bc00d00ca00d428283b900f9007600e800900e60044001806101f6018c08f8435076e1f9c0c1836d241a00d476d80fc803b00dc00e4059808a022404f4037808a0224004802f013d007601b83b9002e0f5c00e403780060012004c001000e0024002800d005200d490681811d76021a014c035003d0026014800300c60044000804d000e00d40048df5023900a6014801106de00040268007002a062401b813c8093000c2b0806280530e4c02c80031781005e90681808027005c0098049005101060248040805f00bc00940278092009a00fc017003d002600b80088147012408140a1802e03fa04fc0490151027609b80128137005c0f0409980920d3a04bc0490379025600b817c81270a34009409181de004a047c7990025023600b8c6a81171d94009408988fe004a042cec50025020e4ac80128103012472f407fa066004a03ec01722f6004a03dce2d002501e66bf801280e3012467f406f9f92004a036c049105101ae024869480d31e5c009406780921cfa030c7290025017e0248d2a80bb005c03e4007802e001a02dc0171891015e12b801280ab09540094053802e0332028c0530025013e04c8012809705ec009403980be004a019c017181100861dc801d8026012481987651f921e5c178814a802f005c00e8011031100760028013009a01b40318031003a04fc04286d30d4e2b2a00bc013009a01b40318031003a10d400b802106de001409f81128043013c06940178002004c00e8609009a395c6d78021002e05a411a8e510372055c539810902c9007600e81c0804b011c01c401d802600044638001009e0074019804b004900ce00980350c1201b40db92231ed20602012c013009200740278001006a01b403180310c1200cc0b781ab2412060476383d3004a1dfa019c03500c63e0456181b0803b004c0278001006a01b4031801d0066014402a805700623e040bc81e50355015e07b81b080ab02dc7c0817480a304d4099816d02fe06ba019c013009e00cc00e806d20f6135c06d86e8809f004c84380008097004c036807100b100ce00980330c120a0c00040338002004c00e82530b3a00cc02f85151afe45346b885928067004c019806d00c6012c5dd800501a63e040ab404b8026015c2ce8253003a00cc21e804b009e014418084d900aa04c202bc0130b3a094c00e8033087a012c02780510b220f0c2c9853502ba1fbc13e40518c0a143402d404f8026012c129859d006600740368051009e015c02e83c307a6164472081810c0a14cc5dd80af039222ca02ec04b006601748d64051803a04c2027c0130096094c2ce8f0d00660074304805100c2121c2ab80c30b26145c033832d06ae013a033c0130b3a094c00e804b00a200cc03084870aae030c2c98517087a1824786805b06ae37e2030c03307a6016202ec01d09b101462ce801d09b2014202dd0ff002501464d080510d221a3448a4051922e1a4c49e40338096000400980330c12094c2ce8f0d00a2016c2c9851706ae18241a582c880b7012401a801d06660d2427f83d88067017400980330c120004129805100b501762ce800080b736bc0c7810680af004c03682eb006618240288114803b004c00e80010b3e094c01a8057009601b403181a70312001400a8127085e00c47cd814d0ed6)) (q (ReplayFast.packedGroup 2 0x2e0048005000200d4014800b033a0654007806901be00dc012804e801f00240108011031a05a40258e510241002e000800500160094016804f02d2012c00e80291ca20702005c007000a00040148011006a025402e800b0082047401b80d2801700e40028df30d9634e400e811d008608e403c808502d2) (ReplayFast.packedGroup 1 0x24002800d0006068c000803b0056001c0118019007a20aa003c009000a068c001800d005600ec26a861d1061001600380050022002c000809b0261))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26646 : (runProg 6 (evenMask 217) (s26646,get4 s26646 0) p26646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h39 h44 h56 h72 h82 h85 h86 h94 h103 h104 h108 h114
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s26646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4358 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1016 82),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2152,Z7390,Z2152,Z2152⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1251 u72 72) u86 86),Z6824,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2382,Z7739,Z2382,Z2382⟩,Z3265⟩,⟨⟨Z592,(R (R Z5505 u56 56) u86 86),Z592,Z592⟩,⟨(R u94 Z1530 94),(R (R Z7130 u44 44) u108 108),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u114 Z2584 114),(R (R Z7819 u44 44) u108 108),(R u114 Z2584 114),(R u114 Z2584 114)⟩,Z3508⟩,⟨⟨Z755,Z6195,Z755,Z755⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7257 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2836,Z3825⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1044 21),(R (R Z6646 u44 44) u108 108),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2209,Z7460,Z2209,Z2209⟩,(R u121 Z3137 121)⟩,⟨⟨Z406,(R (R Z4886 u8 8) u72 72),Z406,Z406⟩,⟨(R u94 Z1345 94),(R Z6857 u104 104),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2418,Z7755,Z2418,Z2418⟩,Z3304⟩,⟨⟨Z631,(R (R Z5770 u36 36) u56 56),Z631,Z631⟩,⟨(R u27 Z1559 27),(R Z7150 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2642,Z7846,Z2642,Z2642⟩,Z3614⟩,⟨⟨Z776,Z6274,Z776,Z776⟩,⟨(R Z1813 u103 103),(R (R Z7277 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2896,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4766 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,Z6746,Z1158,Z1158⟩,⟨(R u101 Z2316 101),Z7478,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨Z483,(R Z5161 u56 56),Z483,Z483⟩,⟨(R u91 Z1389 91),Z6876,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2445,(R Z7775 u104 104),Z2445,Z2445⟩,Z3341⟩,⟨⟨Z675,(R Z5871 u56 56),Z675,Z675⟩,⟨Z1606,Z7179,Z1606,Z1606⟩,Z2698,Z3663⟩,⟨⟨Z809,Z6534,Z809,Z809⟩,⟨(R u101 Z1891 101),Z7305,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2935 121),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4802 u8 8) u72 72) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,(R (R Z6772 u44 44) u108 108),Z1199,Z1199⟩,⟨(R Z2351 u38 38),(R Z7665 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3233⟩,⟨⟨(R u27 Z522 27),(R Z5399 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z7062,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 (R u114 Z2523 114) 121),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,Z3403⟩,⟨⟨Z710,Z6018,Z710,Z710⟩,⟨(R u94 Z1648 94),(R Z7230 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R (R Z2777 u38 38) u56 56),Z3749⟩,⟨⟨(R u114 (R u82 Z924 82) 114),Z6568,(R u114 (R u82 Z924 82) 114),(R u114 (R u82 Z924 82) 114)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z7362 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,(R u121 Z2973 121),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,(R Z6612 u104 104),Z1025,Z1025⟩,⟨Z2163,(R (R Z7427 u44 44) u108 108),Z2163,Z2163⟩,(R Z3076 u44 44)⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R Z4859 u8 8) u36 36) u72 72),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6841 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2388,(R Z7743 u104 104),Z2388,Z2388⟩,Z3271⟩,⟨⟨Z603,(R Z5634 u56 56),Z603,Z603⟩,⟨(R u94 Z1538 94),Z7134,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u114 Z2588 114),(R (R Z7824 u44 44) u108 108),(R u114 Z2588 114),(R u114 Z2588 114)⟩,Z3525⟩,⟨⟨Z760,(R Z6204 u104 104),Z760,Z760⟩,⟨(R u114 Z1750 114),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2845,Z3839⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4730,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6670,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2220 u108 108),(R Z7464 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1352 94),(R Z6861 u104 104),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2427,Z7760,Z2427,Z2427⟩,Z3308⟩,⟨⟨Z645,(R (R Z5785 u36 36) u56 56),Z645,Z645⟩,⟨(R u27 Z1570 27),(R (R Z7154 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2647,Z3620⟩,⟨⟨Z781,Z6290,Z781,Z781⟩,⟨Z1847,Z7281,Z1847,Z1847⟩,(R Z2906 u104 104),Z3885⟩⟩,⟨⟨⟨Z88,(R (R (R Z4774 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨(R u21 Z1164 21),Z6754,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2325,(R (R Z7645 u44 44) u108 108),Z2325,Z2325⟩,Z3195⟩,⟨⟨Z492,Z5176,Z492,Z492⟩,⟨(R u91 Z1393 91),Z7038,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2455,(R (R Z7780 u44 44) u108 108),Z2455,Z2455⟩,Z3359⟩,⟨⟨(R u6 Z682 6),Z5964,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R Z1632 u30 30),Z7185,(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R u37 (R u21 Z2710 21) 37),Z3670⟩,⟨⟨Z819,(R (R Z6542 u44 44) u108 108),Z819,Z819⟩,⟨(R u101 Z1899 101),(R (R Z7336 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2940 121),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4810 u8 8) u72 72) u86 86),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1203,Z6777,Z1203,Z1203⟩,⟨Z2362,(R (R Z7671 u44 44) u108 108),Z2362,Z2362⟩,Z3245⟩,⟨⟨(R u91 Z546 91),(R Z5426 u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),(R Z7074 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u114 Z2568 114),(R Z7803 u104 104),(R u114 Z2568 114),(R u114 Z2568 114)⟩,Z3433⟩,⟨⟨Z724,Z6026,Z724,Z724⟩,⟨Z1652,Z7234,Z1652,Z1652⟩,(R u114 Z2784 114),Z3757⟩,⟨⟨(R u27 Z941 27),(R (R Z6576 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2093 121),(R Z7371 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u114 Z2977 114) 121),(R Z4238 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4538 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1029 82),(R Z6620 u104 104),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2167 u108 108),(R (R Z7446 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6845,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2395,(R Z7747 u104 104),Z2395,Z2395⟩,Z3280⟩,⟨⟨(R Z614 u108 108),Z5736,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z7139,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2618,(R (R Z7829 u44 44) u108 108),Z2618,Z2618⟩,Z3566⟩,⟨⟨Z765,Z6248,Z765,Z765⟩,⟨Z1760,(R Z7269 u104 104),Z1760,Z1760⟩,(R Z2856 u103 103),Z3859⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z4744 u8 8) u72 72),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z6731,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u37 Z2284 37),(R (R Z7469 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3158⟩,⟨⟨(R u65 Z450 65),(R (R Z4903 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),(R (R Z6867 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2433 u103 103),Z7765,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3313⟩,⟨⟨Z665,(R Z5847 u56 56),Z665,Z665⟩,⟨(R u91 Z1585 91),Z7159,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u114 Z2677 114),Z3637⟩,⟨⟨Z790,(R (R Z6322 u44 44) u108 108),Z790,Z790⟩,⟨(R (R Z1865 u104 104) u108 108),Z7287,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z2911 u104 104),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4782 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,Z6759,Z1183,Z1183⟩,⟨Z2335,(R Z7652 u104 104),Z2335,Z2335⟩,(R u94 Z3200 94)⟩,⟨⟨Z501,(R Z5189 u56 56),Z501,Z501⟩,⟨(R u27 Z1398 27),(R (R Z7046 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2477,Z7786,Z2477,Z2477⟩,Z3376⟩,⟨⟨(R Z694 u30 30),Z5994,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1640,(R Z7194 u104 104),Z1640,Z1640⟩,(R u101 Z2732 101),Z3692⟩,⟨⟨(R Z827 u72 72),Z6550,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u101 Z1904 101) u103 103),Z7353,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u121 Z2944 121),(R (R (R Z4036 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4828 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6786 u44 44) u108 108),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2371,Z7675,Z2371,Z2371⟩,Z3252⟩,⟨⟨(R u91 Z555 91),(R Z5461 u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1470 u30 30),Z7108,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u114 (R u82 Z2574 82) 114),(R Z7807 u104 104),(R u114 (R u82 Z2574 82) 114),(R u114 (R u82 Z2574 82) 114)⟩,Z3449⟩,⟨⟨Z739,Z6146,Z739,Z739⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7249 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u114 Z2796 114),Z3811⟩,⟨⟨(R u91 Z977 91),Z6590,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2106 121),(R Z7375 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u114 Z2981 114) 121),(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4658 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,(R (R Z6641 u44 44) u108 108),Z1034,Z1034⟩,⟨(R Z2193 u44 44),Z7450,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4874 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1328 u18 18) u30 30),Z6850,(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,⟨(R Z2406 u39 39),(R (R Z7751 u44 44) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3299⟩,⟨⟨Z618,(R Z5749 u56 56),Z618,Z618⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z7146 u104 104),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2630,Z7836,Z2630,Z2630⟩,Z3591⟩,⟨⟨Z772,(R Z6262 u104 104),Z772,Z772⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z7273 u44 44) u108 108),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2889,Z3868⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4759 u8 8) u72 72),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1148,(R (R Z6741 u44 44) u108 108),Z1148,Z1148⟩,⟨(R u101 Z2307 101),(R (R Z7473 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3180 u30 30)⟩,⟨⟨Z472,(R Z5088 u86 86),Z472,Z472⟩,⟨(R u91 Z1384 91),Z6871,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2438,(R Z7771 u104 104),Z2438,Z2438⟩,Z3317⟩,⟨⟨Z670,Z5851,Z670,Z670⟩,⟨(R u91 Z1592 91),Z7171,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u114 Z2685 114),Z3645⟩,⟨⟨(R Z801 u8 8),Z6460,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7300 u44 44) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u121 Z2931 121),(R (R (R Z3991 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4796 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u85 85),Z6764,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2342,(R Z7661 u104 104),Z2342,Z2342⟩,(R u94 Z3204 94)⟩,⟨⟨Z509,Z5366,Z509,Z509⟩,⟨(R u27 Z1402 27),Z7058,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7793,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3384⟩,⟨⟨(R u94 Z703 94),(R (R Z6002 u44 44) u108 108),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1644 94),Z7198,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R Z2748 u85 85),Z3716⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z6562,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1957 u70 70) u104 104),Z7357,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u57 Z2950 57),Z4126⟩⟩,⟨⟨⟨Z191,(R (R Z4846 u8 8) u72 72),Z191,Z191⟩,⟨Z1245,Z6792,Z1245,Z1245⟩,⟨Z2378,(R (R Z7734 u44 44) u108 108),Z2378,Z2378⟩,Z3260⟩,⟨⟨Z565,(R (R Z5470 u36 36) u86 86),Z565,Z565⟩,⟨Z1489,Z7112,Z1489,Z1489⟩,⟨(R u114 (R u82 Z2580 82) 114),(R Z7812 u104 104),(R u114 (R u82 Z2580 82) 114),(R u114 (R u82 Z2580 82) 114)⟩,Z3469⟩,⟨⟨Z751,Z6168,Z751,Z751⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7253,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2829 u39 39) u56 56),Z3820⟩,⟨⟨Z985,Z6600,Z985,Z985⟩,⟨Z2135,(R (R Z7381 u44 44) u108 108),Z2135,Z2135⟩,(R u57 (R u27 Z3014 27) 57),(R Z4314 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4378,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1018 82),(R Z6606 u104 104),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2160,Z7391,Z2160,Z2160⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u6 Z264 6),(R (R Z4856 u8 8) u72 72),(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R Z1252 u72 72),Z6826,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2383,Z7740,Z2383,Z2383⟩,Z3267⟩,⟨⟨Z593,(R Z5506 u86 86),Z593,Z593⟩,⟨(R u94 Z1532 94),Z7131,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u114 (R u82 Z2585 82) 114),(R (R Z7820 u44 44) u108 108),(R u114 (R u82 Z2585 82) 114),(R u114 (R u82 Z2585 82) 114)⟩,Z3517⟩,⟨⟨Z757,Z6196,Z757,Z757⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R Z7258 u44 44) u108 108),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,Z2837,Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4710 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1046 21),(R (R Z6648 u44 44) u108 108),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2211,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2211,Z2211⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4887 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z1347 82),(R Z6858 u104 104),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2420,Z7756,Z2420,Z2420⟩,Z3305⟩,⟨⟨(R Z640 u5 5),(R (R Z5779 u36 36) u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1560 27),(R Z7151 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2644,Z7850,Z2644,Z2644⟩,Z3615⟩,⟨⟨Z777,Z6276,Z777,Z777⟩,⟨(R Z1814 u103 103),Z7278,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2898,Z3881⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4767 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1160 21),Z6748,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2317 101),Z7482,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u94 Z3188 94)⟩,⟨⟨Z485,Z5165,Z485,Z485⟩,⟨(R u91 Z1390 91),Z6878,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2449,(R (R Z7776 u44 44) u108 108),Z2449,Z2449⟩,Z3351⟩,⟨⟨(R u6 Z676 6),Z5958,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1626,(R Z7180 u104 104),Z1626,Z1626⟩,Z2700,Z3665⟩,⟨⟨Z810,Z6536,Z810,Z810⟩,⟨(R u101 Z1892 101),Z7333,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2937 121),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1200 u85 85),Z6773,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2353 u38 38),(R (R Z7667 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3234⟩,⟨⟨(R u27 Z531 27),Z5401,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),Z7065,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3415⟩,⟨⟨(R u94 Z713 94),Z6020,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1649,(R (R Z7231 u44 44) u108 108),Z1649,Z1649⟩,(R (R Z2778 u38 38) u50 50),Z3750⟩,⟨⟨(R u114 (R u82 Z925 82) 114),(R Z6570 u104 104),(R u114 (R u82 Z925 82) 114),(R u114 (R u82 Z925 82) 114)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7363 u44 44) u108 108),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 (R u114 Z2974 114) 121),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4502,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1026 82),(R Z6614 u104 104),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z2164 u108 108),Z7428,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3096⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6842,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2389,(R Z7744 u104 104),Z2389,Z2389⟩,Z3274⟩,⟨⟨Z605,(R (R Z5713 u36 36) u56 56),Z605,Z605⟩,⟨(R u94 Z1539 94),Z7135,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2594,(R (R Z7825 u44 44) u108 108),Z2594,Z2594⟩,Z3546⟩,⟨⟨Z761,(R (R Z6206 u44 44) u108 108),Z761,Z761⟩,⟨Z1751,(R Z7266 u104 104),Z1751,Z1751⟩,Z2850,Z3841⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4733 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6680,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2221 u108 108),(R Z7465 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1377 27),(R (R Z6863 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2429 u103 103),Z7761,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3310⟩,⟨⟨Z647,(R Z5798 u56 56),Z647,Z647⟩,⟨(R u27 Z1572 27),(R (R Z7155 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2656,Z3632⟩,⟨⟨Z783,Z6304,Z783,Z783⟩,⟨Z1848,Z7282,Z1848,Z1848⟩,(R Z2908 u104 104),Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4776 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R Z6756 u104 104),Z1180,Z1180⟩,⟨Z2329,Z7646,Z2329,Z2329⟩,(R u94 Z3197 94)⟩,⟨⟨Z497,Z5177,Z497,Z497⟩,⟨Z1394,Z7041,Z1394,Z1394⟩,⟨Z2464,(R (R Z7781 u44 44) u108 108),Z2464,Z2464⟩,Z3372⟩,⟨⟨Z684,Z5972,Z684,Z684⟩,⟨(R u94 Z1634 94),Z7186,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u37 (R u21 Z2716 21) 37),Z3689⟩,⟨⟨Z822,(R (R Z6544 u44 44) u108 108),Z822,Z822⟩,⟨(R u101 Z1901 101),Z7337,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2941 121),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R (R Z4811 u8 8) u72 72) u86 86),Z176,Z176⟩,⟨Z1206,Z6778,Z1206,Z1206⟩,⟨Z2366,(R (R Z7672 u44 44) u108 108),Z2366,Z2366⟩,Z3246⟩,⟨⟨(R u91 Z548 91),(R Z5430 u86 86),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R (R Z7075 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u114 Z2570 114),(R Z7804 u104 104),(R u114 Z2570 114),(R u114 Z2570 114)⟩,Z3441⟩,⟨⟨Z726,Z6130,Z726,Z726⟩,⟨Z1657,Z7235,Z1657,Z1657⟩,(R u114 Z2790 114),Z3763⟩,⟨⟨(R u91 Z967 91),Z6580,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2096 121),(R Z7372 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2978 121),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4542,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1031 82),(R Z6624 u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2168,Z7447,Z2168,Z2168⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6846,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2401,(R (R Z7748 u44 44) u108 108),Z2401,Z2401⟩,Z3283⟩,⟨⟨(R Z615 u108 108),Z5737,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z7140,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2623,(R (R Z7830 u44 44) u108 108),Z2623,Z2623⟩,Z3570⟩,⟨⟨Z768,Z6254,Z768,Z768⟩,⟨Z1765,(R Z7270 u104 104),Z1765,Z1765⟩,(R Z2857 u103 103),Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1099 21),Z6732,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z2285 37),(R (R Z7470 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3166⟩,⟨⟨Z455,(R (R Z5017 u36 36) u56 56),Z455,Z455⟩,⟨(R u91 Z1381 91),(R (R Z6868 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2434 u103 103),Z7766,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3314⟩,⟨⟨Z666,(R Z5848 u56 56),Z666,Z666⟩,⟨(R u91 Z1586 91),Z7160,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2681,Z3641⟩,⟨⟨Z793,Z6338,Z793,Z793⟩,⟨(R (R Z1866 u104 104) u108 108),Z7290,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u57 Z2915 57),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4783 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,Z6760,Z1184,Z1184⟩,⟨Z2336,(R (R Z7653 u44 44) u108 108),Z2336,Z2336⟩,Z3201⟩,⟨⟨Z506,Z5191,Z506,Z506⟩,⟨(R u27 Z1399 27),Z7047,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7788,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3378⟩,⟨⟨Z698,Z5996,Z698,Z698⟩,⟨Z1641,(R (R Z7195 u44 44) u108 108),Z1641,Z1641⟩,(R u101 Z2734 101),Z3694⟩,⟨⟨(R Z828 u72 72),Z6552,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1936 101),(R Z7354 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2945 121),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6787,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2374,Z7679,Z2374,Z2374⟩,Z3257⟩,⟨⟨(R u91 Z557 91),(R Z5462 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1476 94),Z7109,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u114 (R u82 Z2577 82) 114),(R Z7808 u104 104),(R u114 (R u82 Z2577 82) 114),(R u114 (R u82 Z2577 82) 114)⟩,Z3456⟩,⟨⟨Z744,Z6150,Z744,Z744⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7250 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2803 u86 86),Z3813⟩,⟨⟨(R u91 Z979 91),Z6592,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2109 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2982 121),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4659 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R (R Z6642 u44 44) u108 108),Z1035,Z1035⟩,⟨(R Z2194 u44 44),Z7451,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4876 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1329 u18 18) u30 30),Z6851,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R Z2407 u39 39),(R (R Z7752 u44 44) u108 108),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3301⟩,⟨⟨Z621,Z5750,Z621,Z621⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z7147 u104 104),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2632,Z7837,Z2632,Z2632⟩,Z3595⟩,⟨⟨Z773,(R Z6264 u104 104),Z773,Z773⟩,⟨Z1799,(R (R Z7274 u44 44) u108 108),Z1799,Z1799⟩,Z2890,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4761 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1150 21),Z6742,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z2310 101),Z7474,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3181 u30 30)⟩,⟨⟨Z475,(R Z5150 u36 36),Z475,Z475⟩,⟨(R u91 Z1385 91),Z6872,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2439,(R Z7772 u104 104),Z2439,Z2439⟩,Z3322⟩,⟨⟨Z671,Z5852,Z671,Z671⟩,⟨(R u91 Z1596 91),Z7173,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u114 Z2687 114),Z3649⟩,⟨⟨(R Z802 u8 8),(R Z6464 u104 104),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 Z1885 37),Z7301,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2932 121),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4797 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u85 85),Z6769,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2345,(R Z7662 u104 104),Z2345,Z2345⟩,Z3205⟩,⟨⟨Z510,Z5370,Z510,Z510⟩,⟨(R u91 Z1421 91),Z7059,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7794,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3385⟩,⟨⟨Z704,Z6006,Z704,Z704⟩,⟨(R u94 Z1645 94),Z7199,(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2753,Z3722⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z6563,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z7359,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,(R u57 Z2952 57),(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4847 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z6821 u104 104),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2379,Z7735,Z2379,Z2379⟩,Z3262⟩,⟨⟨Z576,(R (R Z5490 u56 56) u86 86),Z576,Z576⟩,⟨(R Z1499 u85 85),Z7113,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u114 Z2581 114),(R Z7814 u104 104),(R u114 Z2581 114),(R u114 Z2581 114)⟩,Z3470⟩,⟨⟨Z752,Z6170,Z752,Z752⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7254,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2830 u39 39) u56 56),Z3821⟩,⟨⟨Z989,(R (R (R Z6601 u44 44) u104 104) u108 108),Z989,Z989⟩,⟨(R Z2141 u44 44),(R (R Z7382 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4326 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4406 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1021,(R Z6608 u104 104),Z1021,Z1021⟩,⟨Z2161,Z7395,Z2161,Z2161⟩,Z3052⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R Z4857 u8 8) u72 72),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1253 u72 72) u86 86),Z6839,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2385,(R (R (R Z7741 u44 44) u104 104) u108 108),Z2385,Z2385⟩,Z3268⟩,⟨⟨Z596,(R Z5507 u86 86),Z596,Z596⟩,⟨(R u94 Z1533 94),Z7132,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u114 (R u82 Z2586 82) 114),(R (R Z7821 u44 44) u108 108),(R u114 (R u82 Z2586 82) 114),(R u114 (R u82 Z2586 82) 114)⟩,Z3519⟩,⟨⟨Z758,Z6200,Z758,Z758⟩,⟨(R (R Z1737 u38 38) u50 50),Z7259,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,Z2839,Z3833⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1051 21),Z6654,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2214,(R Z7462 u104 104),Z2214,Z2214⟩,(R u121 Z3142 121)⟩,⟨⟨Z429,(R (R Z4888 u8 8) u72 72),Z429,Z429⟩,⟨(R u94 (R u82 Z1350 82) 94),(R Z6859 u104 104),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨Z2421,Z7757,Z2421,Z2421⟩,Z3306⟩,⟨⟨(R Z642 u5 5),(R (R Z5783 u36 36) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1565 27),(R (R Z7152 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2645,Z3616⟩,⟨⟨Z778,Z6282,Z778,Z778⟩,⟨Z1815,Z7279,Z1815,Z1815⟩,Z2900,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1161 21),Z6749,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z2320 101),Z7643,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u94 Z3193 94)⟩,⟨⟨Z488,(R Z5174 u56 56),Z488,Z488⟩,⟨(R u91 Z1391 91),Z6879,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2450,(R (R Z7777 u44 44) u108 108),Z2450,Z2450⟩,Z3352⟩,⟨⟨Z678,Z5960,Z678,Z678⟩,⟨(R Z1628 u30 30),(R (R Z7181 u44 44) u108 108),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u37 Z2703 37),Z3666⟩,⟨⟨Z813,(R Z6538 u104 104),Z813,Z813⟩,⟨(R u101 Z1893 101),Z7334,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2938 121),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4806 u8 8) u72 72) u86 86),Z141,Z141⟩,⟨Z1201,Z6774,Z1201,Z1201⟩,⟨(R Z2354 u38 38),(R (R Z7668 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3239⟩,⟨⟨(R u91 Z541 91),Z5415,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z7070,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3417⟩,⟨⟨(R u94 Z716 94),Z6022,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1650,Z7232,Z1650,Z1650⟩,(R (R (R Z2779 u38 38) u50 50) u56 56),Z3752⟩,⟨⟨(R u114 (R u82 Z929 82) 114),(R Z6572 u104 104),(R u114 (R u82 Z929 82) 114),(R u114 (R u82 Z929 82) 114)⟩,⟨(R u57 Z2067 57),Z7367,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2975 121),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4506,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1027 82),(R Z6616 u104 104),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z2165 u108 108),Z7429,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨Z300,(R (R (R Z4863 u8 8) u36 36) u72 72),Z300,Z300⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6843,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2392,(R Z7745 u104 104),Z2392,Z2392⟩,Z3276⟩,⟨⟨Z608,(R Z5734 u56 56),Z608,Z608⟩,⟨(R u94 Z1542 94),(R Z7137 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2597,(R (R Z7826 u44 44) u108 108),Z2597,Z2597⟩,Z3550⟩,⟨⟨Z763,Z6222,Z763,Z763⟩,⟨(R u114 Z1752 114),(R Z7267 u104 104),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R Z2853 u103 103),Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4736 u8 8) u72 72) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6686,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2276,(R Z7467 u104 104),Z2276,Z2276⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4901 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),(R (R Z6864 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2430 u103 103),Z7762,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3311⟩,⟨⟨Z648,(R Z5819 u56 56),Z648,Z648⟩,⟨(R u91 Z1580 91),(R (R Z7156 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u114 Z2674 114),Z3633⟩,⟨⟨Z784,Z6310,Z784,Z784⟩,⟨Z1854,Z7285,Z1854,Z1854⟩,(R Z2909 u104 104),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4777 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,(R (R Z6757 u44 44) u108 108),Z1181,Z1181⟩,⟨Z2332,Z7647,Z2332,Z2332⟩,Z3198⟩,⟨⟨Z498,(R Z5187 u56 56),Z498,Z498⟩,⟨(R u27 Z1395 27),Z7043,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2465,Z7782,Z2465,Z2465⟩,Z3373⟩,⟨⟨(R u6 Z686 6),Z5990,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u94 Z1635 94),Z7187,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u37 (R u21 Z2720 21) 37),Z3690⟩,⟨⟨(R Z824 u72 72),Z6546,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1902 101),Z7338,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2942 121),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R (R Z4812 u8 8) u72 72) u86 86),Z182,Z182⟩,⟨Z1212,Z6783,Z1212,Z1212⟩,⟨Z2367,Z7673,Z2367,Z2367⟩,Z3247⟩,⟨⟨(R u91 Z550 91),(R (R Z5433 u36 36) u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z7076,Z1446,Z1446⟩,⟨(R u114 (R u82 Z2571 82) 114),(R Z7805 u104 104),(R u114 (R u82 Z2571 82) 114),(R u114 (R u82 Z2571 82) 114)⟩,Z3443⟩,⟨⟨Z728,(R Z6140 u104 104),Z728,Z728⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7236,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u114 Z2791 114),Z3789⟩,⟨⟨(R u91 Z971 91),Z6582,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2100 121),(R Z7373 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2979 121),Z4246⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1032,(R Z6628 u104 104),Z1032,Z1032⟩,⟨(R Z2169 u108 108),Z7448,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6847,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2403 u39 39),(R (R Z7749 u44 44) u108 108),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3293⟩,⟨⟨(R Z616 u108 108),(R Z5747 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1549 94),Z7144,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2626,(R (R Z7831 u44 44) u108 108),Z2626,Z2626⟩,Z3572⟩,⟨⟨Z770,Z6256,Z770,Z770⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z7271 u104 104),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,(R Z2858 u103 103),Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4751 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z6738,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u37 Z2291 37),(R (R Z7471 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3172⟩,⟨⟨Z459,(R Z5038 u56 56),Z459,Z459⟩,⟨(R u91 Z1382 91),Z6869,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2435,(R (R (R Z7769 u44 44) u104 104) u108 108),Z2435,Z2435⟩,Z3315⟩,⟨⟨Z668,(R Z5849 u56 56),Z668,Z668⟩,⟨(R u91 Z1590 91),Z7162,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2682,Z3642⟩,⟨⟨Z796,Z6348,Z796,Z796⟩,⟨(R Z1867 u104 104),Z7297,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u57 Z2929 57),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4792 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z6761,Z1193,Z1193⟩,⟨Z2339,Z7657,Z2339,Z2339⟩,(R u94 Z3202 94)⟩,⟨⟨Z507,(R Z5294 u56 56),Z507,Z507⟩,⟨(R u27 Z1400 27),Z7050,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7789,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3380⟩,⟨⟨(R u94 Z700 94),(R Z5998 u104 104),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1642,Z7196,Z1642,Z1642⟩,(R u101 Z2738 101),Z3696⟩,⟨⟨(R Z829 u72 72),Z6558,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1937 101),(R (R Z7355 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2947 57),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1232,Z6790,Z1232,Z1232⟩,⟨Z2376,Z7685,Z2376,Z2376⟩,Z3258⟩,⟨⟨(R u91 Z558 91),(R Z5463 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1477 94),(R Z7110 u104 104),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u114 Z2578 114),(R Z7810 u104 104),(R u114 Z2578 114),(R u114 Z2578 114)⟩,Z3460⟩,⟨⟨Z745,Z6160,Z745,Z745⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7251,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2806,Z3816⟩,⟨⟨(R u91 Z980 91),Z6596,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2112,(R (R Z7378 u44 44) u108 108),Z2112,Z2112⟩,(R u57 (R u27 Z3003 27) 57),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4662,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1040,(R (R Z6643 u44 44) u108 108),Z1040,Z1040⟩,⟨(R Z2195 u44 44),(R Z7453 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4882 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1330 u30 30),Z6855,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2414,(R (R Z7753 u44 44) u108 108),Z2414,Z2414⟩,Z3302⟩,⟨⟨Z622,Z5751,Z622,Z622⟩,⟨Z1553,(R Z7148 u104 104),Z1553,Z1553⟩,⟨Z2639,Z7839,Z2639,Z2639⟩,Z3596⟩,⟨⟨Z774,(R (R Z6266 u44 44) u108 108),Z774,Z774⟩,⟨Z1811,(R (R Z7275 u44 44) u108 108),Z1811,Z1811⟩,Z2892,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1151 21),Z6743,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z2311 101),Z7475,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3182 u30 30)⟩,⟨⟨Z480,(R Z5152 u36 36),Z480,Z480⟩,⟨(R u91 Z1387 91),Z6873,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2443,(R Z7773 u104 104),Z2443,Z2443⟩,Z3326⟩,⟨⟨Z672,(R Z5869 u56 56),Z672,Z672⟩,⟨(R u91 Z1597 91),Z7176,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u114 Z2688 114),Z3651⟩,⟨⟨Z806,(R (R Z6466 u44 44) u108 108),Z806,Z806⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z7303,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R u121 Z2933 121),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4798 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u85 85),Z6770,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2348,(R Z7663 u104 104),Z2348,Z2348⟩,Z3211⟩,⟨⟨Z511,Z5372,Z511,Z511⟩,⟨(R u91 Z1423 91),(R Z7060 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 (R u114 Z2516 114) 121),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,Z3386⟩,⟨⟨(R u94 Z707 94),Z6008,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1646 94),Z7200,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R (R Z2774 u38 38) u50 50) u56 56),Z3743⟩,⟨⟨(R u114 (R u82 Z913 82) 114),Z6564,(R u114 (R u82 Z913 82) 114),(R u114 (R u82 Z913 82) 114)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z7360,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u57 Z2953 57),Z4146⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1249 u86 86),(R (R Z6822 u44 44) u108 108),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2380,Z7736,Z2380,Z2380⟩,Z3263⟩,⟨⟨(R Z588 u44 44),(R (R Z5503 u56 56) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1527 94),Z7128,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u114 (R u82 Z2582 82) 114),(R Z7817 u104 104),(R u114 (R u82 Z2582 82) 114),(R u114 (R u82 Z2582 82) 114)⟩,Z3472⟩,⟨⟨Z753,Z6176,Z753,Z753⟩,⟨Z1712,Z7255,Z1712,Z1712⟩,(R (R Z2831 u39 39) u56 56),Z3823⟩,⟨⟨Z1008,(R (R (R Z6602 u44 44) u104 104) u108 108),Z1008,Z1008⟩,⟨Z2148,Z7385,Z2148,Z2148⟩,(R u121 (R u91 Z3029 91) 121),(R Z4342 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4442,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1022,(R Z6610 u104 104),Z1022,Z1022⟩,⟨Z2162,(R Z7426 u104 104),Z2162,Z2162⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R Z4858 u8 8) u72 72),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6840 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2386,(R Z7742 u104 104),Z2386,Z2386⟩,Z3270⟩,⟨⟨Z602,(R Z5508 u86 86),Z602,Z602⟩,⟨(R u94 Z1536 94),Z7133,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u114 (R u82 Z2587 82) 114),(R (R Z7822 u44 44) u108 108),(R u114 (R u82 Z2587 82) 114),(R u114 (R u82 Z2587 82) 114)⟩,Z3524⟩,⟨⟨Z759,(R Z6202 u104 104),Z759,Z759⟩,⟨Z1749,Z7262,Z1749,Z1749⟩,Z2841,Z3837⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6664,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2219 u108 108),(R Z7463 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z6860 u104 104),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨Z2424,Z7758,Z2424,Z2424⟩,Z3307⟩,⟨⟨(R Z643 u5 5),(R (R Z5784 u36 36) u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1566 27),(R (R Z7153 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2646,Z3619⟩,⟨⟨Z780,Z6284,Z780,Z780⟩,⟨(R Z1817 u103 103),Z7280,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2903,Z3883⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4772 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 Z1162 21),Z6752,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2322 101),(R Z7644 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u94 Z3194 94)⟩,⟨⟨Z491,Z5175,Z491,Z491⟩,⟨(R u91 Z1392 91),Z6882,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2451,(R (R Z7779 u44 44) u108 108),Z2451,Z2451⟩,Z3353⟩,⟨⟨(R u6 Z680 6),Z5962,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1629 u30 30),Z7182,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u37 Z2708 37),Z3668⟩,⟨⟨Z816,(R Z6540 u104 104),Z816,Z816⟩,⟨(R u101 Z1898 101),(R Z7335 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2939 121),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u86 86),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1202,Z6776,Z1202,Z1202⟩,⟨Z2356,(R (R Z7670 u44 44) u108 108),Z2356,Z2356⟩,Z3240⟩,⟨⟨(R u91 Z544 91),Z5417,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z7072,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2532 121),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3432⟩,⟨⟨(R Z719 u70 70),Z6024,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1651,Z7233,Z1651,Z1651⟩,(R u114 Z2780 114),Z3756⟩,⟨⟨(R (R u82 Z930 82) u86 86),(R (R Z6574 u44 44) u108 108),(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨(R u57 Z2076 57),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2976 121),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4526,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1028 82),(R Z6618 u104 104),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2166 u108 108),(R Z7445 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3100⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6844,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2394,(R Z7746 u104 104),Z2394,Z2394⟩,Z3277⟩,⟨⟨(R Z613 u108 108),Z5735,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 Z1545 94),(R (R Z7138 u44 44) u108 108),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2600,(R (R Z7827 u44 44) u108 108),Z2600,Z2600⟩,Z3564⟩,⟨⟨Z764,Z6224,Z764,Z764⟩,⟨(R u114 Z1755 114),(R Z7268 u104 104),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R Z2855 u103 103),Z3858⟩⟩,⟨⟨⟨Z35,(R (R (R Z4741 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6688,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2278 37),(R (R Z7468 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3155⟩,⟨⟨(R u65 Z447 65),(R (R Z4902 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1379 91),(R (R Z6866 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2432 u103 103),Z7764,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3312⟩,⟨⟨Z650,(R Z5843 u56 56),Z650,Z650⟩,⟨(R u91 Z1584 91),(R (R Z7157 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u114 Z2676 114),Z3635⟩,⟨⟨Z787,(R Z6320 u104 104),Z787,Z787⟩,⟨Z1860,Z7286,Z1860,Z1860⟩,(R Z2910 u104 104),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4781 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1182,Z6758,Z1182,Z1182⟩,⟨Z2333,Z7650,Z2333,Z2333⟩,(R u94 Z3199 94)⟩,⟨⟨Z499,(R Z5188 u56 56),Z499,Z499⟩,⟨(R u27 Z1397 27),(R Z7045 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2471,Z7784,Z2471,Z2471⟩,Z3375⟩,⟨⟨(R u6 Z689 6),Z5992,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u94 Z1636 94),Z7192,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R u101 Z2729 101),Z3691⟩,⟨⟨Z826,Z6548,Z826,Z826⟩,⟨(R u101 Z1903 101),Z7340,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2943 121),(R (R (R Z4034 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨Z183,(R (R (R Z4822 u8 8) u56 56) u72 72),Z183,Z183⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6785 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2368,Z7674,Z2368,Z2368⟩,Z3251⟩,⟨⟨(R u91 Z554 91),(R (R Z5460 u56 56) u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z7079,Z1447,Z1447⟩,⟨(R u114 Z2573 114),(R Z7806 u104 104),(R u114 Z2573 114),(R u114 Z2573 114)⟩,Z3446⟩,⟨⟨Z733,(R (R Z6142 u44 44) u108 108),Z733,Z733⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7248,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2793,Z3810⟩,⟨⟨(R u91 Z973 91),Z6584,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2102 121),(R Z7374 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u114 Z2980 114) 121),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1033,(R (R Z6630 u44 44) u108 108),Z1033,Z1033⟩,⟨Z2170,Z7449,Z2170,Z2170⟩,(R u57 Z3106 57)⟩,⟨⟨Z343,(R (R Z4869 u8 8) u72 72),Z343,Z343⟩,⟨Z1307,(R (R Z6849 u44 44) u108 108),Z1307,Z1307⟩,⟨(R Z2404 u39 39),(R (R Z7750 u44 44) u108 108),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3294⟩,⟨⟨(R Z617 u108 108),(R Z5748 u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2627,(R (R Z7832 u44 44) u108 108),Z2627,Z2627⟩,Z3574⟩,⟨⟨Z771,Z6258,Z771,Z771⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z7272 u44 44) u108 108),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z2887,Z3866⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1111 6),(R Z6740 u104 104),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z2304 101),(R (R Z7472 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3175⟩,⟨⟨Z460,Z5066,Z460,Z460⟩,⟨(R u91 Z1383 91),Z6870,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2437,(R Z7770 u104 104),Z2437,Z2437⟩,Z3316⟩,⟨⟨Z669,Z5850,Z669,Z669⟩,⟨(R u91 Z1591 91),Z7170,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u114 Z2684 114),Z3644⟩,⟨⟨(R Z799 u8 8),Z6456,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7299 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u121 Z2930 121),(R (R (R Z3990 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,Z6762,Z1194,Z1194⟩,⟨Z2341,(R (R (R Z7660 u44 44) u104 104) u108 108),Z2341,Z2341⟩,(R u94 Z3203 94)⟩,⟨⟨Z508,(R (R Z5323 u56 56) u86 86),Z508,Z508⟩,⟨(R u27 Z1401 27),Z7056,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2485 u104 104),Z7790,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3382⟩,⟨⟨Z701,(R Z6000 u104 104),Z701,Z701⟩,⟨(R u94 Z1643 94),Z7197,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u101 Z2740 101),Z3707⟩,⟨⟨Z830,Z6561,Z830,Z830⟩,⟨(R u101 Z1939 101),Z7356,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2949 57),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4842 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1236,Z6791,Z1236,Z1236⟩,⟨Z2377,(R Z7733 u104 104),Z2377,Z2377⟩,Z3259⟩,⟨⟨Z560,(R (R (R Z5469 u36 36) u56 56) u86 86),Z560,Z560⟩,⟨(R u94 Z1483 94),(R (R Z7111 u44 44) u108 108),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u114 Z2579 114),(R Z7811 u104 104),(R u114 Z2579 114),(R u114 Z2579 114)⟩,Z3465⟩,⟨⟨Z747,Z6166,Z747,Z747⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7252,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2827 u39 39) u56 56),Z3817⟩,⟨⟨(R u91 Z982 91),Z6598,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2117,(R (R Z7380 u44 44) u108 108),Z2117,Z2117⟩,(R u57 (R u27 Z3012 27) 57),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4666,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1043 21),(R (R Z6644 u44 44) u108 108),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2207,(R (R Z7454 u44 44) u108 108),Z2207,Z2207⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4885 u8 8) u56 56) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u94 (R u82 Z1344 82) 94),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨Z2415,Z7754,Z2415,Z2415⟩,Z3303⟩,⟨⟨Z628,Z5752,Z628,Z628⟩,⟨(R u27 Z1554 27),(R Z7149 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2641,Z7840,Z2641,Z2641⟩,Z3613⟩,⟨⟨Z775,Z6270,Z775,Z775⟩,⟨(R Z1812 u103 103),(R (R Z7276 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2894,Z3879⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4765 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1152 21),Z6745,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2313 101),Z7476,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3184 u30 30)⟩,⟨⟨Z481,Z5158,Z481,Z481⟩,⟨(R u91 Z1388 91),Z6875,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2444,(R Z7774 u104 104),Z2444,Z2444⟩,Z3339⟩,⟨⟨(R u6 Z673 6),(R Z5870 u56 56),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1598 91),Z7178,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2692,Z3661⟩,⟨⟨Z807,Z6472,Z807,Z807⟩,⟨(R u101 Z1890 101),Z7304,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2934 121),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4799 u8 8) u72 72) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u85 85),(R Z6771 u104 104),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2350 u38 38),(R Z7664 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3219⟩,⟨⟨(R u27 Z518 27),(R (R Z5378 u36 36) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),(R (R Z7061 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 (R u114 Z2519 114) 121),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u121 (R u114 Z2519 114) 121),(R u121 (R u114 Z2519 114) 121)⟩,Z3390⟩,⟨⟨(R u94 Z709 94),Z6010,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1647 94),Z7228,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R (R (R Z2776 u38 38) u50 50) u56 56),Z3746⟩,⟨⟨(R u114 (R u82 Z918 82) 114),Z6566,(R u114 (R u82 Z918 82) 114),(R u114 (R u82 Z918 82) 114)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z7361,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,(R u57 Z2956 57),Z4162⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4852 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1250 u72 72) u86 86),Z6823,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2381,Z7738,Z2381,Z2381⟩,Z3264⟩,⟨⟨(R Z589 u44 44),(R (R Z5504 u56 56) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1529 94),(R Z7129 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u114 (R u82 Z2583 82) 114),(R (R Z7818 u44 44) u108 108),(R u114 (R u82 Z2583 82) 114),(R u114 (R u82 Z2583 82) 114)⟩,Z3475⟩,⟨⟨Z754,Z6193,Z754,Z754⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),Z7256,(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,Z2834,Z3824⟩,⟨⟨(R Z1011 u18 18),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2150,Z7389,Z2150,Z2150⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4355 u56 56) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26646 ok26646)
