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
private def s36387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 1071953475720052784) (lf 57349)) (node (lf 123705863938201) (lf 139648446742556) (lf 123705863938201) (lf 123705863938201)) (node (lf 954873085387358340) (lf 1112519959374577678) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726115) (lf 9445723832432693313544) (lf 15906726115) (lf 15906726115))) (node (node (lf 756688309476966532) (lf 3457383) (lf 8560289158177139441734) (lf 756688309476966532)) (node (lf 1342130966160048162) (lf 16107962464) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12544308438262509879316) (lf 990879885126164512) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056419) (lf 1071934784022380558) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 15033983072) (lf 5838675991) (lf 5838675991)) (node (lf 1515701) (lf 131953475354668) (lf 1515701) (lf 1515701)) (node (lf 12839492374438441811996) (lf 120958292295760) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727732019293) (lf 1044916484390387732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10805813403) (lf 1144019867797536832) (lf 10805813403) (lf 10805813403)) (node (lf 138551351525532) (lf 136355548954724) (lf 138551351525532) (lf 138551351525532)) (node (lf 140752589652128) (lf 8191020976244990836744) (lf 140752589652128) (lf 140752589652128)) (node (lf 9482770506746634698944) (lf 8781713113267584204826) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1138823) (lf 3547567) (lf 108864805060676) (lf 1138823)) (node (lf 98967322116228) (lf 12080021548) (lf 98967322116228) (lf 98967322116228)) (node (lf 128106595147913) (lf 98416223453204) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135039063399416012) (lf 8191020979543525720078) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 148437156880390) (lf 3424627) (lf 1071977664975962192) (lf 148437156880390)) (node (lf 7449468943) (lf 9150395792063801491480) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 11812134960) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 9445795893325266255886) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759285257) (lf 1116999920441557020) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564823) (lf 131956428505132) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 14764703795) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 8707863083279293595668) (lf 16980549869) (lf 16980549869))) (node (node (lf 52228882915343) (lf 131956428857440) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 693629112828510216) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 9445426594857286320136) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8707745996286051516448) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3342667) (lf 127556503011396) (lf 565253)) (node (lf 11745419399) (lf 105565196386356) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 1153057304226037780) (lf 1925339) (lf 1925339)) (node (lf 1144046262788374758) (lf 8560009904213916385294) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161240211) (lf 3473789) (lf 130856782774366) (lf 14161240211)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 16577495108) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 87970862596116) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 131954482937896) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1008911876358930496) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 999920075568562268) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099733975230) (lf 8191147086930162090010) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 1144040762276560998) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575585) (lf 1112510063367127048) (lf 12953575585) (lf 12953575585)) (node (lf 9076843046387410583718) (lf 8191147077034557440008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375385) (lf 130852622024736) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 999907975236288582) (lf 11208302727)) (node (lf 12416589993) (lf 136352327729216) (lf 12416589993) (lf 12416589993)) (node (lf 6107619411) (lf 999897533902471194) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 8117450176030667472910) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 99516339626131) (lf 1597484) (lf 9445804944504986124382) (lf 99516339626131)) (node (lf 1080969475564880040) (lf 1035937876733116456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9224371956933029675162) (lf 16577511494) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 882786896194338836) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618172539944263818) (lf 1135014320159031342) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16845889723) (lf 139651399532644) (lf 16845889723) (lf 16845889723)) (node (lf 70925010329681) (lf 6493893499862860808200) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002337) (lf 999883785980477466) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 53328528793625) (lf 16107372568) (lf 53328528793625) (lf 53328528793625)) (node (lf 581699) (lf 882803942785318926) (lf 581699) (lf 581699)) (node (lf 1117024664621465800) (lf 990866690986868744) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408169) (lf 8117450194722365145136) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 129754184122416) (lf 155655)) (node (lf 1008894837821505688) (lf 123155906297886) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1468220762288046086) (lf 720657307662549012) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1126030764565946594) (lf 8781695088973470040072) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 900812294652502150) (lf 3244397) (lf 9445777909713082318918) (lf 900812294652502150)) (node (lf 401453) (lf 15435874404) (lf 401453) (lf 401453)) (node (lf 121510330785941) (lf 1062937480237834272) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 127552879132686) (lf 1859763) (lf 1859763))) (node (node (lf 10268893319) (lf 1966219) (lf 10268893319) (lf 10268893319)) (node (lf 2007221) (lf 1008911876090232876) (lf 2007221) (lf 2007221)) (node (lf 123709890928845) (lf 127550328799283) (lf 123709890928845) (lf 123709890928845)) (node (lf 14020102025499227619420) (lf 120956211920916) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345243) (lf 13423370340) (lf 14832345243) (lf 14832345243)) (node (lf 4362592315) (lf 135800021213210) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 9445399573259522048008) (lf 15772442787) (lf 15772442787)) (node (lf 3195139) (lf 792721500716531744) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3260741) (lf 8707755023276515573828) (lf 1204363)) (node (lf 12080922756) (lf 14362001452) (lf 12080922756) (lf 12080922756)) (node (lf 1044945627757707400) (lf 12013699092) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438291503) (lf 6493947546356924235790) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86871016292486) (lf 3252619) (lf 1062977062656868432) (lf 86871016292486)) (node (lf 131403519221927) (lf 756690506016423964) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609976631495) (lf 1112510066051481648) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549845) (lf 7305604288900155785236) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954929301) (lf 1008893187278503966) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023575) (lf 1135043453861691436) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 16577708126) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 8781713109969049321492) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 1117015860944044099) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 806241099449761800) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 720650712538939400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293453) (lf 8560181050895361425440) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 8191345268403510935620) (lf 13221568645)) (node (lf 1384489) (lf 105565599039546) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 1112485875318915098) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696983726) (lf 7231916388498450808846) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46730922074131) (lf 3408255) (lf 140753058660456) (lf 46730922074131)) (node (lf 35737416605737) (lf 1116978477548732444) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586587) (lf 1062957276212330564) (lf 6107586587) (lf 6107586587)) (node (lf 13872496543863466164280) (lf 8707583860102396117012) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738724379) (lf 95666840125484) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526441) (lf 9371954901322555981888) (lf 12953526441) (lf 12953526441)) (node (lf 122610245099679) (lf 1112519964609069148) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841401) (lf 107762474844186) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592719) (lf 139654084452478) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744801) (lf 1044933528968298504) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500755045) (lf 107761266884616) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162395) (lf 8707854082677108604960) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355835527) (lf 3277151) (lf 1153030364848586822) (lf 13355835527)) (node (lf 15637881001) (lf 1638500) (lf 15637881001) (lf 15637881001)) (node (lf 14295916691) (lf 1071941381091909658) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 8781532962685419290638) (lf 958563) (lf 958563))) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (node (lf 483379) (lf 1080987067146305576) (lf 483379) (lf 483379)) (node (lf 53332555816989) (lf 1044943972181000243) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114833147) (lf 8560172037099036901396) (lf 17114833147) (lf 17114833147))) (node (node (lf 18143888236565) (lf 864793392365174842) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953542813) (lf 136355549610104) (lf 12953542813) (lf 12953542813)) (node (lf 53332555735073) (lf 8117206978352254140424) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224751857) (lf 1153006175592775706) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 53330676293661) (lf 98966515908636) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630403) (lf 98415820800014) (lf 1630403) (lf 1630403)) (node (lf 9150666052579047833768) (lf 1071931485487497224) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162411) (lf 8781532981377116962864) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 8560280138883256778800) (lf 548883)) (node (lf 1008911880453062808) (lf 139648580960286) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127008023044231) (lf 1112485874916261908) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639370194860933164) (lf 5682263785514463297550) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 3020136453) (lf 3211631) (lf 14898937936) (lf 3020136453)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 882803945067020336) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131109) (lf 8560280120191559106574) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546503) (lf 16644595832) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 1144019866924613676) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 129749620490291) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599021) (lf 130851816718356) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832345237) (lf 138551888470140) (lf 14832345237) (lf 14832345237)) (node (lf 4228341791) (lf 1466487) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 7305604282303086018568) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326211) (lf 8560081971703559094304) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3227975) (lf 990899676335702084) (lf 1597587)) (node (lf 6912548903) (lf 16912449580) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 1112516661242298388) (lf 876635) (lf 876635)) (node (lf 1648386740300070958) (lf 84671925010446) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1204243) (lf 3449251) (lf 1153052355081388112) (lf 1204243)) (node (lf 131403384938639) (lf 1008892084880769052) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 1062946277069520944) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991351) (lf 8559982885914686996500) (lf 991351) (lf 991351))) (node (node (lf 101715631349909) (lf 1116999920575774750) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639449) (lf 1080980470881746996) (lf 3825639449) (lf 3825639449)) (node (lf 52232909938719) (lf 15838666860) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358985967) (lf 87971265249306) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122606352326811) (lf 1144037463741677664) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862469153) (lf 891811141637423112) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777095) (lf 8560009900915381501960) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 999887084515360800) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3391829) (lf 9445723865418042146884) (lf 1105927)) (node (lf 10920940896786378440712) (lf 136351925076026) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 22549364817) (lf 1112497969947000858) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363561) (lf 8117360104038119899150) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801155093) (lf 13087473688) (lf 8707863122861712195676) (lf 46732801155093)) (node (lf 106114751783081) (lf 109962437427240) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832853203) (lf 1071964471440556100) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284712) (lf 792714903646765076) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10404368998033204142098) (lf 136348770959404) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 131956429357152) (lf 16711622825) (lf 16711622825)) (node (lf 1008928926708973726) (lf 1153057309192093790) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023808577) (lf 8707745992987516633114) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140627843104910) (lf 1144050657881211000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17248559281) (lf 1071955126732570632) (lf 17248559281) (lf 17248559281)) (node (lf 1621361843598311464) (lf 8781532959386884407304) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3490077) (lf 9445732852826087604256) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 129755660517446) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 16913072252) (lf 128104984289417) (lf 128104984289417)) (node (lf 1744981) (lf 1112485875721568288) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8191246159524894654478) (lf 2023669) (lf 2023669))) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1532083) (lf 1080990365681238056) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 1112519963132674118) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 891794095449096212) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237069845) (lf 1135009370007896122) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980074653) (lf 9371981940512506298464) (lf 16980074653) (lf 16980074653)) (node (lf 141302345490653) (lf 8781289765007005958152) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224686273) (lf 129752707727386) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10625756967207516225564) (lf 116558702215196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1459212463387459588) (lf 990869989521514510) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8255283307) (lf 127552476479496) (lf 8255283307) (lf 8255283307)) (node (lf 3326251) (lf 8191246178216592326704) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8560289146082511536176) (lf 1138821)) (node (lf 1368227) (lf 11275108392) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 1112496870032703508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091597) (lf 7305577264003856629774) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 147337511141380) (lf 3342703) (lf 17180917840) (lf 147337511141380)) (node (lf 26941189316623) (lf 138555109113976) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269653364884) (lf 96762392371248) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 8560289127390813863950) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 136352864600108) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344028) (lf 130849266335795) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653533) (lf 8707854076080038838292) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52229017165851) (lf 131955758227542) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341855) (lf 1112467182413004808) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418583777378) (lf 8191047997842755108872) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3178761) (lf 107762877497376) (lf 3178761) (lf 3178761)))) (node (node (node (lf 73733) (lf 3195211) (lf 1071964470836330564) (lf 73733)) (node (lf 11342766215) (lf 116559910174766) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 1112518860265586708) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 7231844330904412749838) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 3219847) (lf 130856648556636) (lf 10403094675)) (node (lf 1071953480082833550) (lf 1080962877084827676) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9076798001593970114710) (lf 107764152664132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 6493974571253223391252) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635278484) (lf 878297596123529256) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120705081) (lf 109964048498752) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357932669026334) (lf 15972884590) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 140204578824415) (lf 7305703371390492999706) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606352326799) (lf 138551552344164) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806492703664705503264) (lf 9127223304) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 131407143526567) (lf 7231916385199915925512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3358995) (lf 120957017227296) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 9445777908613570691140) (lf 4764852231)) (node (lf 15637749927) (lf 117660629778496) (lf 15637749927) (lf 15637749927)) (node (lf 22549364817) (lf 10335182874) (lf 22549364817) (lf 22549364817)) (node (lf 132507057856689) (lf 8781442890692871716878) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83418980840616371454885892) (lf 13087522846) (lf 8781695135152958406748) (lf 83418980840616371454885892)) (node (lf 105564995961000) (lf 8265006128515753967656) (lf 105564995961000) (lf 105564995961000)) (node (lf 16846151899) (lf 108863664291910) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315186360) (lf 8560081965106489327636) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407194837147) (lf 1035935128356700206) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341787) (lf 126457259802724) (lf 4228341787) (lf 4228341787)) (node (lf 1843297) (lf 1153049056546455603) (lf 1843297) (lf 1843297)) (node (lf 70926889394241) (lf 108861986488346) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 18144022470681) (lf 10200907800) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197695649) (lf 1112470481350590478) (lf 141300197695649) (lf 141300197695649)) (node (lf 136905372803273) (lf 8191246156226359771144) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211553) (lf 9445804910420125663264) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188972293469052932) (lf 3539301) (lf 8560280150977884684358) (lf 1188972293469052932)) (node (lf 3959808045) (lf 123159664394326) (lf 3959808045) (lf 3959808045)) (node (lf 64327672045637) (lf 135800424103968) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007219) (lf 990869989521752078) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 14228676692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112869908) (lf 109962840096812) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12839492374438441861204) (lf 1466448) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 9445624759837960749076) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241394717) (lf 131954281373760) (lf 6241394717) (lf 6241394717)) (node (lf 16980025501) (lf 9298276029010826690656) (lf 16980025501) (lf 16980025501)) (node (lf 140752589668572) (lf 7231790284410349322248) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303419248833) (lf 8707854079378573721626) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 123705863954589) (lf 126454307012636) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342661) (lf 1112516660839645198) (lf 112713432342661) (lf 112713432342661)) (node (lf 909419) (lf 8191345235418162102280) (lf 909419) (lf 909419)) (node (lf 3375413) (lf 990888681219424304) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 120958090969136) (lf 155653)) (node (lf 123708011454621) (lf 10603560990) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 1153019920428040206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16846266603) (lf 8707863076682223829000) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803497552822404) (lf 3309929) (lf 8707863110767084290118) (lf 900803497552822404)) (node (lf 1342130966965370924) (lf 136354475212896) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12544308434414017740820) (lf 999887084515123232) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 1152999578523009038) (lf 2056403) (lf 2056403))) (node (node (lf 5838725143) (lf 1138788) (lf 5838725143) (lf 5838725143)) (node (lf 12416622741) (lf 109963645501484) (lf 12416622741) (lf 12416622741)) (node (lf 123709890978005) (lf 135804450734160) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492573) (lf 1062930883168305172) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682651) (lf 116561655914580) (lf 121506840682651) (lf 121506840682651)) (node (lf 138550948823196) (lf 1117024664419237990) (lf 138550948823196) (lf 138550948823196)) (node (lf 6913040483) (lf 8559955857719852957704) (lf 6913040483) (lf 6913040483)) (node (lf 9482770504547611443392) (lf 9445804907121590779930) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1204359) (lf 3178821) (lf 8117459212916736180292) (lf 1204359)) (node (lf 12080971938) (lf 12885426220) (lf 12080971938) (lf 12080971938)) (node (lf 128106595131529) (lf 81371847065620) (lf 128106595131529) (lf 128106595131529)) (node (lf 138554371817676) (lf 8559955861018387841038) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 148437157003279) (lf 3473779) (lf 1153042459476590672) (lf 148437157003279)) (node (lf 61026049777679) (lf 1135017067461705752) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672278) (lf 16577331248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 5903651739295679725588) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598996) (lf 1135014318951071772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023615) (lf 1117015860944044076) (lf 2023615) (lf 2023615)) (node (lf 53332690034775) (lf 14765416540) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980549853) (lf 8781650059574266019860) (lf 16980549853) (lf 16980549853))) (node (node (lf 52231030431759) (lf 131956428505155) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325103) (lf 806229004821676040) (lf 12819325103) (lf 12819325103)) (node (lf 57731273482311) (lf 6493974564656153624584) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195149) (lf 8781532972581023940640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 129755526299716) (lf 4630683653)) (node (lf 15503581351) (lf 13423247412) (lf 15503581351) (lf 15503581351)) (node (lf 1794187) (lf 720660606197432346) (lf 1794187) (lf 1794187)) (node (lf 1080995317913796782) (lf 8707583856803861233678) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 140752387571806) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 9298167905236374257692) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087635) (lf 1112510067393658948) (lf 6376087635) (lf 6376087635)) (node (lf 13872528070710259515496) (lf 8117288049742616723476) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 32437673631771) (lf 1116999921246863400) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 1080987068756918336) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 1112516666074136668) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881518900173848766) (lf 8560081968405024210970) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218076303) (lf 136355549110392) (lf 122606218076303) (lf 122606218076303)) (node (lf 17248559295) (lf 999873890375589896) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266164902) (lf 8707655911099364409352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 140748226822176) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3342685) (lf 1044943972181082182) (lf 13355786375)) (node (lf 11879653513) (lf 138551351017536) (lf 11879653513) (lf 11879653513)) (node (lf 5839151123) (lf 1112511164086730778) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011731837104) (lf 8191237152325639897102) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117110136283283) (lf 11678081070) (lf 9445795942803289505896) (lf 117110136283283)) (node (lf 131954281685160) (lf 131954818482216) (lf 131954281685160) (lf 131954281685160)) (node (lf 1810525) (lf 1112510067527876678) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 107762072190996) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 109964250480692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16845856923) (lf 131956832010342) (lf 16845856923) (lf 16845856923)) (node (lf 53332689952801) (lf 7231763262812585050120) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002305) (lf 1044919782925271066) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53330676293663) (lf 86871887822876) (lf 53330676293663) (lf 53330676293663)) (node (lf 680003) (lf 891811142040076302) (lf 680003) (lf 680003)) (node (lf 1117024664621465768) (lf 999873890375827464) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424553) (lf 8191237171017337569328) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 286727) (lf 3473719) (lf 130853695766576) (lf 286727)) (node (lf 8265006124671624773784) (lf 10604019742) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1468229558381068294) (lf 1112477078823108628) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1941613) (lf 8781713103371979554824) (lf 1941613) (lf 1941613))) (node (node (lf 900812294652502148) (lf 3309933) (lf 8781713137456840015942) (lf 900812294652502148)) (node (lf 7315267629) (lf 1966180) (lf 7315267629) (lf 7315267629)) (node (lf 117112149942421) (lf 1062947929088426016) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 129751902421006) (lf 1728691) (lf 1728691))) (node (node (lf 14429659287) (lf 1966147) (lf 14429659287) (lf 14429659287)) (node (lf 16443154581) (lf 131954280759340) (lf 16443154581) (lf 16443154581)) (node (lf 139103322218709) (lf 127555362160720) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768237) (lf 122055723565076) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10805813397) (lf 126457260564582) (lf 10805813397) (lf 10805813397)) (node (lf 4362592303) (lf 135802974158899) (lf 4362592303) (lf 4362592303)) (node (lf 1053968771877191842) (lf 5903651732698609958920) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3227907) (lf 96767761055776) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3342661) (lf 8781541999571487998020) (lf 1335435)) (node (lf 12080971908) (lf 15033172012) (lf 12080971908) (lf 12080971908)) (node (lf 1044945627757707400) (lf 16577101844) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1648386740300103782) (lf 7231817309306648477710) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 95667109314694) (lf 3375481) (lf 1071984262045827152) (lf 95667109314694)) (node (lf 105015240155279) (lf 8486258964412544385052) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631447) (lf 999895880608145456) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549813) (lf 693635711844433940) (lf 16980549813) (lf 16980549813))) (node (node (lf 84122774184073) (lf 131951999672350) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361316282518) (lf 1144050653250650156) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 16577790056) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 9445795896623801139220) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357615255) (lf 1117015865977405536) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 1112485874110955528) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 87970057289736) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326221) (lf 9445624766435030515744) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3293521) (lf 8560280149878373056580) (lf 1220741)) (node (lf 26940786663433) (lf 13423296570) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480325) (lf 882803943590625306) (lf 15906480325) (lf 15906480325)) (node (lf 132507192107241) (lf 7305703364793423233038) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509587) (lf 3441023) (lf 130857722298476) (lf 46731190509587)) (node (lf 1369121227842879528) (lf 9150620974244193681436) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8255135771) (lf 1112518863486812228) (lf 8255135771) (lf 8255135771)) (node (lf 141303956283625) (lf 8781370836397368541204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 50029859659795) (lf 105562444922924) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526425) (lf 9298276011418640646208) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612319) (lf 1153042459476590643) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841377) (lf 8117450182627737239578) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 7010483411371519295630) (lf 1135043454868357240) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526449) (lf 1112516660436992008) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498665) (lf 8117450172732132589576) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 8781641058972081029152) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 120959567364166) (lf 13355901063)) (node (lf 15637749897) (lf 15436677222) (lf 15637749897) (lf 15637749897)) (node (lf 14698602707) (lf 1153019921233346586) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 891790796914212878) (lf 958547) (lf 958547))) (node (node (lf 117108257235077) (lf 12483387450) (lf 117108257235077) (lf 117108257235077)) (node (lf 417827) (lf 9150593959243499175976) (lf 417827) (lf 417827)) (node (lf 68725718605909) (lf 1112516664597741638) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 8707745989688981749780) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830107) (lf 109964250529850) (lf 2214830107) (lf 2214830107)) (node (lf 16980123835) (lf 9150593983432754987092) (lf 16980123835) (lf 16980123835)) (node (lf 70925010313249) (lf 8190993954647226564616) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224751841) (lf 120956614574106) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 53330676293657) (lf 102265050841116) (lf 53330676293657) (lf 53330676293657)) (node (lf 1728707) (lf 9529876494) (lf 1728707) (lf 1728707)) (node (lf 1117024664621220008) (lf 1152996279988125704) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195179) (lf 891809488611885104) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 8707854091473201627184) (lf 548899)) (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (node (lf 1035945575462789314) (lf 882786895388893204) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1639378441399517228) (lf 5903624714399380570126) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 17985404932) (lf 3244399) (lf 15570108496) (lf 17985404932)) (node (lf 4228259887) (lf 16644964472) (lf 4228259887) (lf 4228259887)) (node (lf 134704470204565) (lf 1112496871911751728) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131093) (lf 8707854072781503954958) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429708439) (lf 16912572540) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 123158724870188) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 129754385449040) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599005) (lf 140747421515796) (lf 16980599005) (lf 16980599005))) (node (node (lf 990879889489084564) (lf 139651400097918) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8523341883) (lf 135805256138803) (lf 8523341883) (lf 8523341883)) (node (lf 64328745951333) (lf 693629114774667272) (lf 64328745951333) (lf 64328745951333)) (node (lf 3514795) (lf 8707655924293503942688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3293511) (lf 999906875724660804) (lf 1597603)) (node (lf 6912598055) (lf 17046683692) (lf 6912598055) (lf 6912598055)) (node (lf 181426532859970) (lf 1062930883168067604) (lf 181426532859970) (lf 181426532859970)) (node (lf 140203907735787) (lf 8559982882616152113166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1812111379) (lf 3473785) (lf 122060555403356) (lf 1812111379)) (node (lf 131404458745999) (lf 131951864676380) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 1071955129416925232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040503) (lf 8707556838504631844884) (lf 1040503) (lf 1040503))) (node (node (lf 101715094446217) (lf 1134993976845107230) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 1035937877941076026) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 16577822828) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 8117288053041151606810) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357582479) (lf 126456924258404) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806208975238511067168) (lf 74772159815688) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 131407277777063) (lf 8707583853505326350344) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260687) (lf 1044923081460154400) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 8707863109667572662340) (lf 1006706695)) (node (lf 89464347826477860678582280) (lf 138550948364346) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 22549364817) (lf 84667764465690) (lf 22549364817) (lf 22549364817)) (node (lf 132507192074417) (lf 8191147080333092323342) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801187861) (lf 10470121500) (lf 8781650099156684619868) (lf 46732801187861)) (node (lf 132503030849705) (lf 1008898681950535720) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846135515) (lf 1112519962998456388) (lf 16846135515) (lf 16846135515)) (node (lf 9445854497302812360888) (lf 96766955749396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404369013426501156891) (lf 878300895061114926) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 1117015866312949856) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479582) (lf 1062977062656868403) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023611969) (lf 8781532969282489057306) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140627843072142) (lf 1144052853146370172) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17248559265) (lf 1112519958971924488) (lf 17248559265) (lf 17248559265)) (node (lf 132506789404873) (lf 9445615746041636225032) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359007) (lf 8707908125872637149216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188963496369373188) (lf 3375461) (lf 130855172161606) (lf 1188963496369373188)) (node (lf 128105521160329) (lf 17047289982) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995625029) (lf 882803943993278496) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 8560181040999756775438) (lf 2056437) (lf 2056437))) (node (node (lf 7822122132367603810436) (lf 1638539) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466531) (lf 1117024660258488360) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 1153030368271532102) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816731) (lf 108861583835156) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241361947) (lf 1135014320964337722) (lf 6241361947) (lf 6241361947)) (node (lf 12953493661) (lf 1117024664016584800) (lf 12953493661) (lf 12953493661)) (node (lf 123710025212065) (lf 5682263782215928414216) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224555201) (lf 130852219371546) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10625756967207516225560) (lf 117658213859356) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1459221259480481796) (lf 990890333842407438) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 893035) (lf 129751499767816) (lf 893035) (lf 893035)) (node (lf 3178801) (lf 8560181059691454447664) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8707863098672456384560) (lf 1204357)) (node (lf 1859747) (lf 126455112319016) (lf 1859747) (lf 1859747)) (node (lf 1035945575395639430) (lf 891811142442729492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399416012) (lf 666610815545278478) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1171471) (lf 3482023) (lf 999920069864292432) (lf 1171471)) (node (lf 61026184060943) (lf 139654620758136) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098995421161226388) (lf 98418102501424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566517) (lf 8707863079980758712334) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143619768341) (lf 878307490654584856) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466535) (lf 139651399532588) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811278492) (lf 130853897093200) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249050861) (lf 8781641052375011262484) (lf 17249050861) (lf 17249050861))) (node (node (lf 18144022421519) (lf 1117010368419266646) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575611) (lf 666607515064238088) (lf 12953575611) (lf 12953575611)) (node (lf 13134568226422340206660) (lf 8559982879317617229832) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211529) (lf 8117450185926272122912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1153029265336959044) (lf 1409359877)) (node (lf 15503532199) (lf 123156980039726) (lf 15503532199) (lf 15503532199)) (node (lf 1679499) (lf 1071938082557026324) (lf 1679499) (lf 1679499)) (node (lf 140203907735727) (lf 720654011073822734) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 3375485) (lf 140752253354076) (lf 14161191059)) (node (lf 1071961176731410574) (lf 8265006121918684200988) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794139) (lf 13153894451) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 7231844334202947633172) (lf 2089207) (lf 2089207))) (node (node (lf 828746454143238280) (lf 878307491728326696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 1035937878343729216) (lf 3825541145) (lf 3825541145)) (node (lf 12913288357932668993566) (lf 16577839214) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 140203773386943) (lf 792718202181648410) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365609119) (lf 131956831969382) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268019740704) (lf 12013600776) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143297191) (lf 792708306576998408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391763) (lf 122056528871456) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 8781713136357328388164) (lf 4764917767)) (node (lf 97318121824393) (lf 123158187999296) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728595) (lf 12013748250) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 7305793436785970806798) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83418980840616371656237060) (lf 13087604776) (lf 9445777921807710224476) (lf 83418980840616371656237060)) (node (lf 1080969475564880040) (lf 9150449844055423057960) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967070875) (lf 108859637760070) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 8707655917696434176020) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 131953073414190) (lf 120409073901723) (lf 120409073901723)) (node (lf 8254873627) (lf 16107765860) (lf 8254873627) (lf 8254873627)) (node (lf 53332690051153) (lf 5460875831733246869512) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926620958785) (lf 8707755000186771390490) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342749213) (lf 105563317338136) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197630113) (lf 1112477078420455438) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803241) (lf 8560181037701221892104) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277089) (lf 7305793455477668479024) (lf 3277089) (lf 3277089)))) (node (node (node (lf 110511187370117) (lf 3359079) (lf 8707854103567829532742) (lf 110511187370117)) (node (lf 7181033517) (lf 139652339056726) (lf 7181033517) (lf 7181033517)) (node (lf 51132995510293) (lf 10737836064) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 999877188910710798) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957885309060) (lf 14362894422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387172460663054386) (lf 954858784151683116) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 12839366271999406669852) (lf 974928) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9372081034554964132026) (lf 9932767252) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241361941) (lf 131954483134528) (lf 6241361941) (lf 6241361941)) (node (lf 105565599989916) (lf 9372063005305799114848) (lf 105565599989916) (lf 105565599989916)) (node (lf 123709958095008) (lf 666607517010395144) (lf 123709958095008) (lf 123709958095008)) (node (lf 9482770506747171700960) (lf 8781641055673546145818) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 106113677910169) (lf 16107405340) (lf 106113677910169) (lf 106113677910169)) (node (lf 954875284611965122) (lf 1062927584633184270) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 876643) (lf 8560280116893024223240) (lf 876643) (lf 876643)) (node (lf 3391797) (lf 999895880608383024) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 122057602613296) (lf 286725)) (node (lf 123708011454617) (lf 102265185058846) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 693635709898276884) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 9445732839631948070920) (lf 16040943843) (lf 16040943843))) (node (node (lf 900812293645844612) (lf 3178861) (lf 8781650087062056714310) (lf 900812293645844612)) (node (lf 1342130966965354530) (lf 138553498501216) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12544308438262509764628) (lf 1044923081459916832) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056371) (lf 120955809267726) (lf 2056371) (lf 2056371))) (node (node (lf 10268893331) (lf 1597540) (lf 10268893331) (lf 10268893331)) (node (lf 12416622741) (lf 131953878057004) (lf 12416622741) (lf 12416622741)) (node (lf 139103053766869) (lf 122052099571763) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366109) (lf 1071938082557263892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361557) (lf 117661167542358) (lf 10537361557) (lf 10537361557)) (node (lf 138551351476380) (lf 135798813253640) (lf 138551351476380) (lf 138551351476380)) (node (lf 15772475619) (lf 8707529810309797806088) (lf 15772475619) (lf 15772475619)) (node (lf 9482761497348356702400) (lf 7231916398394055458848) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335431) (lf 3195205) (lf 8191246189211708604484) (lf 1335431)) (node (lf 11275616388) (lf 1638444) (lf 11275616388) (lf 11275616388)) (node (lf 127556839325892) (lf 135799618797588) (lf 127556839325892) (lf 127556839325892)) (node (lf 138554573168844) (lf 8707529813608332689422) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1215997190170861574) (lf 3506547) (lf 1062971565098647632) (lf 1215997190170861574)) (node (lf 61027123585039) (lf 900806797361922076) (lf 61027123585039) (lf 61027123585039)) (node (lf 12618104419007622332438) (lf 990888681219186736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114389) (lf 6493947549655459119124) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428896601853558792) (lf 810734803673841694) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1368215) (lf 1135030259721961516) (lf 1368215) (lf 1368215)) (node (lf 69825498701915) (lf 16577691740) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980484317) (lf 8707908119275567382548) (lf 16980484317) (lf 16980484317))) (node (node (lf 86440483642843358226989070) (lf 131956429316192) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819325087) (lf 720650710592782344) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 7231844327605877866504) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244301) (lf 891800692518862880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 130855037943876) (lf 10000343173)) (node (lf 15503515783) (lf 123157382692916) (lf 15503515783) (lf 15503515783)) (node (lf 1925259) (lf 792718200235491354) (lf 1925259) (lf 1925259)) (node (lf 1144046262788374702) (lf 8781370833098833657870) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1220629) (lf 3359103) (lf 129757942218856) (lf 1220629)) (node (lf 35737416622125) (lf 9371954881531346681884) (lf 35737416622125) (lf 35737416622125)) (node (lf 8255168603) (lf 999906881429028932) (lf 8255168603) (lf 8255168603)) (node (lf 113643749955258445950943288) (lf 8191075026037589147668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50029859676187) (lf 1135014319756378152) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 9150593972437638709312) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 1112518865097424988) (lf 140202833862815) (lf 140202833862815)) (node (lf 9408965512754617893054) (lf 8707655920994969059354) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365592731) (lf 136355549569144) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115691323553) (lf 999897532694511624) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 7305793433487435923464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490073) (lf 8191345248612301635616) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3162463) (lf 1062958370958999622) (lf 10134610055)) (node (lf 15637815465) (lf 139650862661696) (lf 15637815465) (lf 15637815465)) (node (lf 14430150867) (lf 1062947928685772826) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731804336) (lf 8560172033800502018062) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 99516339658901) (lf 13087653934) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 1117002670025932840) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 999907980940656710) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833403) (lf 8117450179329202356244) (lf 8523833403) (lf 8523833403))) (node (node (lf 8043618172539877081226) (lf 131954483036212) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 1117019164847833190) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329633) (lf 639585919246123016) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358969585) (lf 1062934181703188506) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 35736342732825) (lf 10469343260) (lf 35736342732825) (lf 35736342732825)) (node (lf 811075) (lf 1112497969141694478) (lf 811075) (lf 811075)) (node (lf 1080992019110232232) (lf 1044909887320621064) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457321) (lf 8560172052492199690288) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 140749300564016) (lf 548871)) (node (lf 1008911880453079196) (lf 136350046027806) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023060679) (lf 792714901700608020) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792478821) (lf 9445795890026731372552) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1171595) (lf 3342701) (lf 9445804931310846591046) (lf 1171595)) (node (lf 892973) (lf 16643981412) (lf 892973) (lf 892973)) (node (lf 134705007206597) (lf 1062937480976498720) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056518695862450) (lf 130851414065166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546515) (lf 1966275) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 1116998268757737516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 127551335628880) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050875) (lf 127553281785876) (lf 17249050875) (lf 17249050875))) (node (node (lf 121506840682645) (lf 16107765955) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592287) (lf 16576544819) (lf 4362592287) (lf 4362592287)) (node (lf 59930430972003) (lf 6493947543058389352456) (lf 59930430972003) (lf 59930430972003)) (node (lf 3252619) (lf 8117360113933724549152) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3162439) (lf 9445624786226239815748) (lf 1597579)) (node (lf 2751782947) (lf 1966124) (lf 2751782947) (lf 2751782947)) (node (lf 127556839325832) (lf 990873288056397844) (lf 127556839325832) (lf 127556839325832)) (node (lf 1648378493627318318) (lf 7305604285601620901902) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95668115988618) (lf 3408249) (lf 1153049056546455632) (lf 95668115988618)) (node (lf 131404458762415) (lf 9150341751067296202780) (lf 131404458762415) (lf 131404458762415)) (node (lf 118211661586583) (lf 1044933531652653104) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443416757) (lf 84672327663636) (lf 16443416757) (lf 16443416757))) (node (node (lf 88520954929289) (lf 131954482855966) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515577) (lf 1144052852273938476) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 15838576691) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 7305631313796454940698) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88521357615247) (lf 1135030264486920288) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 882803942382665736) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777123) (lf 8117288043145546956808) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162383) (lf 10738073632) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 8707854102468317904964) (lf 13221666949)) (node (lf 57727649128457) (lf 123157785346106) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906611405) (lf 1112496870435356698) (lf 15906611405) (lf 15906611405)) (node (lf 141303419363565) (lf 792711605111881742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29139004497941) (lf 3539327) (lf 140753327095916) (lf 29139004497941)) (node (lf 1369129474381430828) (lf 9372062967922403770396) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 104576584825608357357961242) (lf 1071964470836232243) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 7231916391796985692180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50031738740763) (lf 123154631229484) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 9372062987713613070400) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 1153042462899437660) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841345) (lf 8191237158922709663770) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8191075032088930599054) (lf 1135043458626453624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526433) (lf 1062947927477813256) (lf 12953526433) (lf 12953526433)) (node (lf 66527500754985) (lf 8560172030501967134728) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277083) (lf 9445723845626832846880) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13356032135) (lf 3342687) (lf 122059079008326) (lf 13356032135)) (node (lf 101716705222793) (lf 1966280) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430134419) (lf 792721498770374688) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 108861181181966) (lf 1007715) (lf 1007715))) (node (node (lf 117110136316053) (lf 13087752250) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 9298167911833444024360) (lf 417811) (lf 417811)) (node (lf 51133398294557) (lf 1062958375723958342) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 8781532965983954173972) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521691) (lf 1116994971498381370) (lf 51129505521691) (lf 51129505521691)) (node (lf 12550840477) (lf 9298167936022699835476) (lf 12550840477) (lf 12550840477)) (node (lf 70925010214945) (lf 8559928836122088685576) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224751809) (lf 122056126218266) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10625612834976808796184) (lf 105563585773596) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1859779) (lf 12013649934) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 120955406614536) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 108863462883376) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 9518817198302440767492) (lf 3522875) (lf 8781641067768174051376) (lf 9518817198302440767492)) (node (lf 319523) (lf 13423149096) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 882803943187972116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1639378441399468076) (lf 6493920524759159963662) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 17985536004) (lf 3285391) (lf 15838576720) (lf 17985536004)) (node (lf 3288719375) (lf 16913399932) (lf 3288719375) (lf 3288719375)) (node (lf 1098999269653364932) (lf 891811144321777712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131061) (lf 8781641049076476379150) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 126457259802668) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 129750358917200) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719085) (lf 8191345242015231868948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 131955624009812) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 135805658841139) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971973) (lf 84671522357256) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 8781442900588476366880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 1044942872669454404) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 102266258800686) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 1062947928283119636) (lf 1679555) (lf 1679555)) (node (lf 132507192090799) (lf 8707556835206096961550) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 127558113624156) (lf 82814444134824463330082835)) (node (lf 855780697969049742) (lf 1116978477548273692) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1108003719927611542) (lf 1112519961656279088) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974951) (lf 8781343814799604269076) (lf 974951) (lf 974951))) (node (node (lf 101715631349897) (lf 1135014319085289502) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 8265096210403906191418) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932669026390) (lf 15972810803) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 141304358887615) (lf 8707583863400931000346) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606352326807) (lf 16107724900) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806492703664705568816) (lf 98415418146824) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 128108608413863) (lf 8781370829800298774536) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293455) (lf 1062937480238071840) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 8781650085962545086532) (lf 4764803079)) (node (lf 11879653543) (lf 139650460008506) (lf 11879653543) (lf 11879653543)) (node (lf 2752593) (lf 98416626106394) (lf 2752593) (lf 2752593)) (node (lf 141303419363505) (lf 8560081961807954444302) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83417800140907063963435012) (lf 13087506460) (lf 9445732885811436437596) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 8264925063722461151272) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853147) (lf 1153029268759904324) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 8117360107336654782484) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426366930962) (lf 878307492130979886) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9150449853405299277976) (lf 1135030264822464608) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621446814) (lf 1062977063395098728) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889590881) (lf 9445615755937240875034) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288670369) (lf 1153019920025387016) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789404841) (lf 108860778528776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 8781695102167609573408) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188972292462395396) (lf 3391845) (lf 140750776959046) (lf 1188972292462395396)) (node (lf 8560118009301034123400) (lf 123159530176596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51132995624981) (lf 1112497970349654048) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007267) (lf 9445624756539425865742) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957885309074) (lf 1638595) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466515) (lf 9298275998224501112872) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 1153057307581481030) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 8117459186528457113620) (lf 17114816699) (lf 17114816699))) (node (node (lf 2214830101) (lf 1008911878976176192) (lf 2214830101) (lf 2214830101)) (node (lf 16980123829) (lf 1135039062526099552) (lf 16980123829) (lf 16980123829)) (node (lf 141302345490593) (lf 5903624711100845686792) (lf 141302345490593) (lf 141302345490593)) (node (lf 141303956250849) (lf 140747824168986) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10625756967207516209176) (lf 123155772080156) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11953940565910645915652) (lf 999897533097164814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 130851011411976) (lf 7449960547) (lf 7449960547)) (node (lf 3211569) (lf 8707755012281399296048) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 8781713125362212110384) (lf 1335429)) (node (lf 12148088995) (lf 136350717116456) (lf 12148088995) (lf 12148088995)) (node (lf 128106595147973) (lf 1112497969544347668) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554573168874) (lf 81373390077966) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1215997190170861574) (lf 3359091) (lf 1044956066809086032) (lf 1215997190170861574)) (node (lf 3154436111) (lf 139654889193596) (lf 3154436111) (lf 3154436111)) (node (lf 9003002017000365523092) (lf 11811577904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 8707908115977032499214) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143619768329) (lf 109964250251288) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466519) (lf 123152013983788) (lf 1466519) (lf 1466519)) (node (lf 9298154428528259072156) (lf 140746078945331) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17249050845) (lf 9445723839029763080212) (lf 17249050845) (lf 17249050845))) (node (node (lf 52229017165839) (lf 1135024766928781398) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575599) (lf 806225706286743560) (lf 12953575599) (lf 12953575599)) (node (lf 13134604255219359170628) (lf 8707556831907562078216) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227913) (lf 8191237162221244547104) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 120959433146436) (lf 4630585349)) (node (lf 11745419427) (lf 16107552814) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 1071938083161489428) (lf 1794243) (lf 1794243)) (node (lf 131407411994799) (lf 87970459942926) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 3391869) (lf 127558247841886) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1035937875927810076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376104027) (lf 13154803780) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 7305631310497920057364) (lf 2023655) (lf 2023655))) (node (node (lf 828750302635278472) (lf 109964250382376) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639529) (lf 1117002671636545600) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195735) (lf 17181335680) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881521099734106334) (lf 96767358402586) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87421577519247) (lf 1117019164512288870) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664302850080) (lf 16577003528) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 9076870068535266394310) (lf 96766150443016) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227925) (lf 127554087092256) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 13288210502) (lf 9597689991)) (node (lf 128104984289447) (lf 12885721152) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839167571) (lf 990876586591281178) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314353) (lf 882783597659455502) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 99516071190675) (lf 1138732) (lf 8781713149551467921500) (lf 99516071190675)) (node (lf 131953275027624) (lf 9371810772940340330536) (lf 131953275027624) (lf 131953275027624)) (node (lf 14698569883) (lf 135802974240838) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 8781442893991406600212) (lf 8523849851) (lf 8523849851))) (node (node (lf 6862900449933387776138) (lf 131954482987054) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751532957909018) (lf 136352864600164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329693) (lf 5682236760618164142088) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002361) (lf 10335420442) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 53328528793629) (lf 13423018008) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933327044768) (lf 806241099852414990) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789159081) (lf 9445624753240890982408) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326241) (lf 882802289357127728) (lf 3326241) (lf 3326241)))) (node (node (node (lf 110512261111941) (lf 3408231) (lf 8781641079862801956934) (lf 110512261111941)) (node (lf 7181131821) (lf 15033204832) (lf 7181131821) (lf 7181131821)) (node (lf 64327672045589) (lf 12013797408) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023635) (lf 1044913185855504398) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 15033524320) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741530132) (lf 1035923578652311596) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839492374438441861148) (lf 2023504) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 990873288056635412) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875818004) (lf 1116998270033264704) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138551351525556) (lf 9372081019704308629600) (lf 138551351525556) (lf 138551351525556)) (node (lf 1153045214564941984) (lf 81372987424776) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482770506747171700928) (lf 9445723842328297963546) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 123705863954585) (lf 136349911810076) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 1112518859862933518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007723) (lf 8707854069482969071624) (lf 1007723) (lf 1007723)) (node (lf 3424565) (lf 1044931877553176624) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 127555160834096) (lf 548869)) (node (lf 864779649745649816) (lf 117658348077086) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1468229559387742274) (lf 806229005626982420) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16846282987) (lf 8707908112678497615880) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 9445732873716808532038) (lf 7379454317793297612932)) (node (lf 1342130966965370914) (lf 139653010145376) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 121510330785989) (lf 1044923082466983968) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 122055320911886) (lf 1859795) (lf 1859795))) (node (node (lf 10671562903) (lf 15436636262) (lf 10671562903) (lf 10671562903)) (node (lf 1482901) (lf 109964048203820) (lf 1482901) (lf 1482901)) (node (lf 121510733455517) (lf 135804584968272) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025499227619436) (lf 1153002877057892372) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 121506572230805) (lf 123158725681248) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 135799618560020) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 8781316786604770230280) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 7305703374689027883040) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3227973) (lf 8560181070686570725444) (lf 1597575)) (node (lf 98967322116228) (lf 14227767340) (lf 98967322116228) (lf 98967322116228)) (node (lf 110514207752328) (lf 9932529684) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 8781316789903305113614) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 3539315) (lf 1153043558988234832) (lf 96217938911367)) (node (lf 97318524477583) (lf 8264898035527627112476) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104422856248573974) (lf 990888683031461936) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114357) (lf 7231817312605183361044) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428900450345598984) (lf 864777999202385950) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023591) (lf 1117019159478976556) (lf 2023591) (lf 2023591)) (node (lf 53332690034719) (lf 14898937907) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872513900345131228) (lf 9445777882225291624468) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614550798358) (lf 1117015862219309152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 1112477078017802248) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 7305631303900850290696) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 108862389141536) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122437) (lf 3244369) (lf 140750642741316) (lf 1122437)) (node (lf 8486285992611741450374) (lf 16107601972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173263921290) (lf 806241100657721370) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1144046262788341934) (lf 9445453619753585475598) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 15944596496403) (lf 3383707) (lf 130857453863016) (lf 15944596496403)) (node (lf 35737416622121) (lf 1035913683048103964) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 1112516664463523908) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515448) (lf 8560009907512451268628) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 50029725442067) (lf 1144021519011135528) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622837) (lf 9298167925027583557696) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 1071977664975962163) (lf 140202699612375) (lf 140202699612375)) (node (lf 2105473) (lf 7305793443383040573466) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 138554572824700) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744817) (lf 1112511162878771208) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 882780299124572168) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 8560280130087163756576) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3211615) (lf 1071965570347958342) (lf 11208351879)) (node (lf 12416524425) (lf 15034024032) (lf 12416524425) (lf 12416524425)) (node (lf 14698586323) (lf 1112518860668239898) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011597586608) (lf 8707745986390446866446) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 117108525703317) (lf 12080734260) (lf 117108525703317) (lf 117108525703317)) (node (lf 434227) (lf 1008898682219397160) (lf 434227) (lf 434227)) (node (lf 68725987057755) (lf 1112511167039520838) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 8191237155624174780436) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 1116999922052169780) (lf 1286173) (lf 1286173)) (node (lf 12953542837) (lf 1135033563357347942) (lf 12953542837) (lf 12953542837)) (node (lf 70925010313297) (lf 78074452492296) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358904001) (lf 1071941381092147226) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 53328528777241) (lf 95667980976156) (lf 53328528777241) (lf 53328528777241)) (node (lf 1614019) (lf 78070694699022) (lf 1614019) (lf 1614019)) (node (lf 1117020816129196200) (lf 1062924286098538504) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522857) (lf 8707746005082144538672) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 8191345257408394657840) (lf 286739)) (node (lf 1008911880453079192) (lf 138549069316126) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127007083520135) (lf 806241100255068180) (lf 127007083520135) (lf 127007083520135)) (node (lf 68726792429613) (lf 9445804897225986129928) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269899) (lf 3162479) (lf 14764703824) (lf 1269899)) (node (lf 7315267629) (lf 16108011622) (lf 7315267629) (lf 7315267629)) (node (lf 121510330671253) (lf 1071944679626792992) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389599349) (lf 140747018862606) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 16644137080) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 1135012667535654956) (lf 1515699) (lf 1515699)) (node (lf 139103322218701) (lf 135805256138832) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067180253) (lf 129752305074196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832378013) (lf 136352865214584) (lf 14832378013) (lf 14832378013)) (node (lf 8523358271) (lf 2023475) (lf 8523358271) (lf 8523358271)) (node (lf 57731139264581) (lf 7231817306008113594376) (lf 57731139264581) (lf 57731139264581)) (node (lf 3318163) (lf 8191147090228696973344) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3211591) (lf 13153992772) (lf 1335443)) (node (lf 3154452519) (lf 16643981356) (lf 3154452519) (lf 3154452519)) (node (lf 127556839309448) (lf 1112511163684077588) (lf 127556839309448) (lf 127556839309448)) (node (lf 1648386740300103726) (lf 693632413309550606) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 783713206178758790) (lf 3424633) (lf 1071986461069115472) (lf 783713206178758790)) (node (lf 131403519221903) (lf 783712100156801052) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976533143) (lf 1062946276330856496) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135043461982617780) (lf 8117261028144852451348) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 88520954912905) (lf 1116979578335592478) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543157) (lf 8265006131814288850990) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451415) (lf 15839158380) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634616894) (lf 720660608143589402) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014166282395) (lf 1144037459983581280) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 1112496869227397128) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 8191075019440519381000) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211535) (lf 990879885126402080) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3375445) (lf 8781641078763290329156) (lf 1613957)) (node (lf 10920940896786848227366) (lf 12483067962) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 129757137707204) (lf 891811142845382682) (lf 129757137707204) (lf 129757137707204)) (node (lf 132507192107185) (lf 96766553096206) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190542357) (lf 10201686040) (lf 140753461313646) (lf 46731190542357)) (node (lf 1369129474381414440) (lf 1080987066475216926) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14967087323) (lf 1071964475467087940) (lf 14967087323) (lf 14967087323)) (node (lf 141303956185273) (lf 7305703368091958116372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10404224882845128286226) (lf 16106676268) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 9372081002112122585152) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479638) (lf 1153043562411065438) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023808609) (lf 8560172040397571784730) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191210140627843104918) (lf 1144050654123114616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953460897) (lf 1112518859460280328) (lf 12953460897) (lf 12953460897)) (node (lf 66527500738601) (lf 8707745983091911983112) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326235) (lf 8707863089876363362336) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3440993) (lf 127556637229126) (lf 1122313)) (node (lf 128105521225897) (lf 16644636792) (lf 128105521225897) (lf 128105521225897)) (node (lf 8043744303020015894674) (lf 792721503333777440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 8117459183229922230286) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136348821) (lf 12886040640) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 131952670441512) (lf 1482931) (lf 1482931)) (node (lf 68725718605853) (lf 1112518863621029958) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 9445615752638705991700) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378261) (lf 1116999922454822970) (lf 1946378261) (lf 1946378261)) (node (lf 16980074677) (lf 1117024663211278420) (lf 16980074677) (lf 16980074677)) (node (lf 12987084341976450695248) (lf 8707502788712033533960) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224686305) (lf 127553684439066) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10625756950164884652056) (lf 13423050780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613893) (lf 16577052686) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 122054918258696) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 8117459201921619902512) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 9445723854422925869104) (lf 1106053)) (node (lf 811043) (lf 123156577386536) (lf 811043) (lf 811043)) (node (lf 1035937878814244998) (lf 882786898811584532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104396091627) (lf 7231790287708884205582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 17985536028) (lf 3309935) (lf 15972810832) (lf 17985536028)) (node (lf 7449485359) (lf 17047617662) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 1112497971423395888) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566565) (lf 9445723835731228196878) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 17046790270) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 16107765804) (lf 2023609) (lf 2023609)) (node (lf 8265136760400524181660) (lf 135805524607056) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249050869) (lf 8560280123490093989908) (lf 17249050869) (lf 17249050869))) (node (node (lf 18144022454287) (lf 1117009268907638868) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341871) (lf 806222407751811080) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 8117261021547782684680) (lf 64328745918533) (lf 64328745918533)) (node (lf 3383707) (lf 882793493264105504) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1062957271447371844) (lf 1089541)) (node (lf 11745435815) (lf 13423198254) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 1062930883906732052) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 6493974567954688507918) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 3187075) (lf 129757136912476) (lf 10134659219)) (node (lf 1071961176731410598) (lf 8264925057125391384604) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553853078) (lf 1112497972765573188) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974935) (lf 9445426601454356086804) (lf 974935) (lf 974935))) (node (node (lf 720660063086346376) (lf 1144001176099864606) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543129) (lf 1008916280579457088) (lf 4362543129) (lf 4362543129)) (node (lf 12913153249393756520478) (lf 15973376110) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 141304358756543) (lf 7231916395095520575514) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282383) (lf 136352529055844) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806492703664705568800) (lf 74774777298952) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407143526599) (lf 9445453616455050592264) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326223) (lf 1153009474127659040) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 9445732872617296904260) (lf 1543626759)) (node (lf 11342766217) (lf 13423345728) (lf 11342766217) (lf 11342766217)) (node (lf 22549364817) (lf 135800021450778) (lf 22549364817) (lf 22549364817)) (node (lf 141303419347177) (lf 8707655914397899292686) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980732527781374738436) (lf 10604339230) (lf 8707908158857985982556) (lf 83418980732527781374738436)) (node (lf 132504104607913) (lf 8264979106917989695528) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070931) (lf 108857020432435) (lf 14967070931) (lf 14967070931)) (node (lf 1121531563521933496) (lf 8191147083631627206676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102815008792731) (lf 107214061469742) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1144037464077221984) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088606) (lf 1112519965414375528) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590849) (lf 891797393983979546) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1318945) (lf 85772107743256) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 1153057303420731400) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915977) (lf 8117459179931387346952) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178785) (lf 8781713116566119088160) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188972293469052934) (lf 3457381) (lf 8191345269503022563398) (lf 1188972293469052934)) (node (lf 3154485283) (lf 138552693194836) (lf 3154485283) (lf 3154485283)) (node (lf 46734814781461) (lf 87966299349024) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 9530114062) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 14228217940) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 655411) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 8707754996888236507156) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521685) (lf 1035935129564659776) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980123805) (lf 1144046261780856928) (lf 16980123805) (lf 16980123805)) (node (lf 141302345474209) (lf 6493920521460625080328) (lf 141302345474209) (lf 141302345474209)) (node (lf 141303956250817) (lf 8560280126788628873242) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 106113677910173) (lf 10469802012) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747322053) (lf 1112511163281424398) (lf 117111747322053) (lf 117111747322053)) (node (lf 8255299691) (lf 140746616209416) (lf 8255299691) (lf 8255299691)) (node (lf 3309873) (lf 11811815472) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 891820483728162884) (lf 1597573)) (node (lf 12148088965) (lf 11677319212) (lf 12148088965) (lf 12148088965)) (node (lf 110514274869385) (lf 81369229582356) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957302051020) (lf 8117234003248553295886) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 148436083138566) (lf 3391859) (lf 1062970465587003472) (lf 148436083138566)) (node (lf 4228243471) (lf 7822122132363240767512) (lf 4228243471) (lf 4228243471)) (node (lf 1098999269653250196) (lf 12013928496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852564533) (lf 8781713106670514438158) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143619751945) (lf 1116999920173121560) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564839) (lf 1035951066443415596) (lf 1564839) (lf 1564839)) (node (lf 9298167940976408625308) (lf 140749501890640) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664527069) (lf 8560289130689348747284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52228882915351) (lf 123152013983811) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575583) (lf 1112470480947937288) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418583777348) (lf 8781343808202534502408) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3326217) (lf 8560172043696106668064) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3293515) (lf 122058944790596) (lf 172037)) (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 1112519959777230868) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 8117288046444081840142) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 3416479) (lf 129757271130206) (lf 14161207443)) (node (lf 1071961176664227982) (lf 1008892085149630492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255152219) (lf 13154312260) (lf 8255152219) (lf 8255152219)) (node (lf 2023639) (lf 720657309608706068) (lf 2023639) (lf 2023639))) (node (node (lf 828750302635262088) (lf 107213658816552) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639513) (lf 8265096213702441074752) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862875) (lf 17181892736) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106302) (lf 8117360110635189665818) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218076311) (lf 1135033563021803622) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575601) (lf 990866690986631176) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266394278) (lf 8117360100739585015816) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277077) (lf 129753110380576) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3195229) (lf 990900775847329862) (lf 10134560903)) (node (lf 128104447402121) (lf 16107700288) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107603027) (lf 990890334647713818) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837160) (lf 107761669537806) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235091) (lf 548908) (lf 8781713150650979549278) (lf 117108257235091)) (node (lf 131954281685166) (lf 109962437885992) (lf 131954281685166) (lf 131954281685166)) (node (lf 16846119067) (lf 13289021510) (lf 16846119067) (lf 16846119067)) (node (lf 8389615723) (lf 7305793440084505690132) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043492070650799079562) (lf 1116999921649516590) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325083) (lf 138551887888484) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051105) (lf 5903597689503081414664) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304359002353) (lf 990876586591518746) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 35736342749209) (lf 123155503644696) (lf 35736342749209) (lf 35736342749209)) (node (lf 565315) (lf 1112485874513608718) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 9127460872) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375401) (lf 107763951239216) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 9445723866517553774662) (lf 110512261243017)) (node (lf 1342104577880981538) (lf 126458870415456) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12544200348022960848916) (lf 16577200160) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023603) (lf 1062927584633421838) (lf 2023603) (lf 2023603))) (node (node (lf 2080579607) (lf 15033172035) (lf 2080579607) (lf 2080579607)) (node (lf 1387172460461703188) (lf 1144009971319816236) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12839492372788973043740) (lf 120952453726259) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889607277) (lf 999880487445594132) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88521223397525) (lf 1135012668542779456) (lf 88521223397525) (lf 88521223397525)) (node (lf 1135012671697354908) (lf 131956831207524) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 140752589668512) (lf 8117233999950018412552) (lf 140752589668512) (lf 140752589668512)) (node (lf 9482770506747171569856) (lf 8781650062872800903194) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 123708011454623) (lf 138548935098396) (lf 123708011454623) (lf 123708011454623)) (node (lf 918844288368394372) (lf 1071955127135223822) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040960235) (lf 8781641045777941495816) (lf 16040960235) (lf 16040960235)) (node (lf 3473717) (lf 1062946276331094064) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p36387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c0f088d7073e072c1b4832511ba23ac15a827911c547461a591d101ce04e28e9c80f0dfa4736221843b11a6146c8e651d1805a00ac00c80210216454a8e4c80f11fa1bf4221843b0a2a23dc278900283c7203c0eb88fd11de1d648d281e303d607a48db88cf11a6041c8e48138901f203c8e7c08f011a393c0cb8f3c901f203c46b51cd811e472e0b581791e7d0d76174814306b9470e174835c901f203c8e188ef0ef224228e1c1d7101e231447751b7811e023418a831103952316047808d236d203e0eb880f201a1d344629197122d23168e188d6901f1d1c8e181d7011e023446b9197039a148448b86b30dba203c1c7872f119e231419b88c710320ed2407c9170dba1acc04781d7011a0734290810703960c441c383a5027223ac8e4872f05d2234c46488bf101e05ac1ae51c9811e023408381cb070e0734290891721ce1acc36e872f1032471646388c4a387470c1d781d7011e06541c691c50e8e077c8ce8193018a039407388e711ee0cbc350918585fa46141da51c7917e206a8e2d1c303ae16028e1c02b0032470c8e28571201a077c3a687571212245c48786bb06a6453c36a85db0d4e089a8e2d1c31ca7235c714c08f011a38a47a081971ca538a6047808d0332067471451c383ae023c0469197039a15c4806874d122d0d4635c83510da5470626381a102a146fe19083dca37b02cc0a850e7811e023408380e50396239c1cf90e711dd209645c8824a377459c1f951b98e4a146a8dbc39f07ba0c540e551b582a246be3e487a0a2c346bc04945df8bbe45828d9c1132363119425a51af87e246b63d58817105546ae1d482b5064a072a8d4c83111521ec28d3c865116e210a8c5c08d2315207e40f8821118546960eb808f005a00ac00c8021011a078c0e6854d075a072c8a988fd03d6233a0f1c8d703c623f20efc8d703be233a406c8c71019468e1d482b48a2314448cec8d3233a235a8d0c1731d4d466e2ea823a9b1705cc6c55195868609d28c4c8ef121e1d4448b423b847617028c3c81b0765270e1ce89c2a2fb461c46951118d720d448be47c38f860bf24e1c23705a20ad24d3c6b922f90bee358833305f526861d5864292f326844e1875b12f125d64ba89a690ab466c42a49af849e0c3488887de92eb25d44d75187a30e4622401c3a723291e563ca880285fb0b9c17e519f8d761ba439e519d83b623ba428c8bf10a1461e0628175230d466e46388aa84a70cf43588252a333244c3ab88ee8fcb226c3f25197811e02342a281cca32b023c8c9c2f10dea0d924d7c9810eb626ba8c8c81d115f22c445749758e9e1d444ba518b8c760ae2129c2530d9225363f2889b1165252e1ba894b0eb6253217dc6c905f607463fd88ac839b073419081d0a30f05ec8c35189811e462c8c447d983de1e8c45c87d8a31f1a04393518d8f2a207a8c4c08f2311462e3e289cea3131f147575187811e3b0c0b78f329eef3ddc0b58fc690b32164440c89b1101227635c86a7068e1b4a3e1c7c302451e5e3cb889d0cdd1f068ba87c08f871fec3e1518590361fee45f87faa3071bd43a048058f2e201418647e3903a22c43f1487b918e21ea8c0c123061a44443e0517f848618e42e1517d8d461b4a8bdc68506553a8e08b832a939f05e475147c582e605ac76147938f261f124e5c2f10d761bd4346497d9396273c3a6897ca2f321ec46387dea2ef0a342f98612a2eb231c42a42bb8dd21cfa15cc2b9063e0aea8b9d17301ad091e10c8246a2e720a43dfc8950f7d45c6232849aa2df13540af516d8d7e042c23284b2a2d71ae48b5514d8d72453256ec6bd047e161c2df413f8ce61a0c24c4137827e0c5409b4adb95ba2b643a78adaa2d70d4435286d6a2d30d3c13a4883827a06ec19543d7869607ec09e43c787ae0f1c195478f8f1e220a8b3c889104f22a441344a78d6e129a8b2c34d0db1105e1f48416a2c71ae48b0c3510db1269e4e789a70ea625f22a3c349069e083a24fc6bf0c66111c23585470de612cc1908740892f125c33b849ea2bf19cc3418494a2bb0d3c8adc10b0279456617a810d21e5455e11d85c2a2ab0d4436b5153820e04142a8844300694546076849aa29f0d4c36c514d86a61b5a8a5c08d01554526089854d075a12cc3418740a28f02548a2c2cb22871e8c45c87f4a283023405480ab010a020c08983a9069e43ca3f4c8b70fd144fe1ef8595007a0fca89ec5950c2144ee3d39139912a218289bc197226b016404f47ef8f1e1fba899c5ff088d44c609780f0a25f0fcc3c6c78d104d44b626b868c8fd722e43f5512b80b244a614d80a0a24f028487dd0fb0fd5449626d8446a247015403a51218bf20a5c140511f8d461b5288ec2710109446e251866f10ae446645f889e8f1b1e343d28094905b22dc4165117804a007404251158be61842889c30d0ff244464638804a21f0e7415f510d84c60212885c7e9116e1e82884c0590141441e1358084a20b010404a50f5875a1ba487a51038f42440645b87aca1ff04b419547c9916e1f2287ec7cb21f722e43d750f9911621ac3d450f788ba128a87ac6bb0a8a1d843a050f38d7a08ec19550f18d7618fc5c1c2430b892bce5c185cb15e543be11d85bea1db0cbc875c2e705f543a608584b284bb09bc12e832aa1cf0cbc1da50e58b0616a2361c6b10d852a8619783371541) (ReplayFast.packedGroup 6 0x22a91ec05523a54466186866f2232201a115c2690655088e115801d044502ae0468067056202aa91dc1bd065548e6268868c84e709cc19547cb91721f2a91bc02f01ed48d6244868ca467011c135822aa427023426d81c3242548c63cd87a391721e8a917c3eb088d48b61f3804f07fd486601c9218a3c7023c8f1486190c222544145213a426057a8f3c1ad23cd48ae37986d4a28700e4126809515ef450c1674af595ea2bb43a78af6a45301740228080a44f1a0430385c10c9148965328a5b0e9e2982911c5c91b0548862b584fca43f0014140521d803600bc112521b88ca1a3290cc24d2245227e44f866ea42f00941125215804a0882909c02301511f5643887d4a42301042ca912ea41f217c4224887910e22e4422520b88e2147203cc449241501de03c800100ed46ee08c820ea27b44f42ca91baa4170f9c9058514a41b1234243920287af041c1eb520b891a121c90251b3a3d61ccc2a786bf2365482606c87bd91521ef2903c237056d24de26789368fbb205c3ee5205a406111a8d8c6bf2361480e30386050d1948060dc91c6815b023405651ff844e0c1419551fd823203ca8e3c575238d47ee39d8552a3f31ccc32251f787da1a328fac55d09f947ce0978082a3e301748a547ab902e1eaa8f7c56d08b11f6e44a87da91971fd4166485f9172217a43fc87f1162232a8f6c4d7096b1afc25a51eb899e1ccc2b88552a3d3023c8f3c0b922dd4796046805d0151478e05c84db02bd478601c8094a3bf1afc35d8556a3bb10dc8edc6bf0d76153a8ecc31b0d1216fa8ebc267010d475630c83848d9b1b3434651d3807201d28e8c16b126602cc8da47cd912a1f328e7c5692171473632a8644a39315a47cc51c78e66154a8dbc049010d1c3638687170d1946ae031841f082d469615a8648a33b462c04a50f9a1f2025a1e4c3c907b20caa8ccc4350876465e17a82f30069462e87c8612a30b42cc2b48fbaa30704d40415147807209348a351618b62107420b4e538b3a0edc8e388749c531e1431d877e93a7159c82347f790d61fda4c0c1b90aa125fe020916092e343cc20b496d84e604cc0434969809a112424783fc926700fc0ba8092925f0214041834f027124ae0d981b7065524a611890e4924f15a422c4925807e026487c8610911721ac4454917809e1002473c34f02791ff622085508c6718cc2234775821e12ca3a0c6bb074e460a36ac6bb0e810ef60c7818b0931078e0f180e5088610ec00c802902ce239c71483bd06060dfc078880302620d4c63891b712fa146c806897f11ad0ef648b86d5077a1ff449789250eea24aa492c9170ffa24cc0b384430876146c8c289288ffb1b5448b88e702ce078c0728443087625fc28d820d18e10ef636a891711ce078c3608925077a249c0a1897f0ffa25a2492c6d5122e239c0f18933028625fc4b887fd90061dfa1dec6d50e8e039419c83bd103a22c43fe86c1122e38a406288e703c61a3c17e896d10061dfc4bf8307124925fe072808d12fe38dc63881a10ae23e3a4bfc08d0aea15dc0b98e510342403a4b6ce2902ce078c47b46d5922e239c0f1900d0daa394c0a1897d100625a44b8875712d925f64be89d312fe1d244c046d59c52059c00c80290d721b5418586a501f1274e3a8875713a5245e473891702e6400a8c2c4f52005447e03987ad8f5a22dc3cc4c7182e63e3248bce2902ce078c07284430876146c28e8491223e15cc2b8854518e2245c806511f8876110c0b3851d1c52124428d81e3011e02340e68577201a447c0ea8323075a245a88fd00d03c60ca436a890ea1cf0c5418881d4921f46644874e53924e24cc3ab892e9c53239c0b78ed2926f15cc28d49178daa4622420c841086523de183837e91cf023c79e48e3904a2112466c041118b02543cec453070f1eac40b884c83d71ae436a41e383c6023c1c3900d122607ac10181ff11a6235c1e683c10f3a23ac178880306ca245c33d86730e921b54487479d811e050c79e41eb92260e1c80688fd0e96245c4848803231607aa2efc6b90bbd1dce04a87a500ea1b66454879c8a231ae436c438787a6078a0f5c8e311d609e446e41e39f1603960f1891303d60ddc07241eba39e03940eb8773070e144407281d70ec607ac7294773a39a14460f18913239e03940eb8773070f231446b41eb8886154c8e4854e81cb078c072891283d3184c3d781df9172221a072c51103ae03948db81df11ce075c047808d088607342a7811303960e941c38521236e23f4477891711d607a40f586b30dca234c467872f027223348c690e691cf1d1c3b5897483bf078c48980e503ae077c8db8511088a239c806876f0c8a474447148e78e8e46243b5c6b9223d077e047808d2355039628880e511de40340f184430ed638a42ab89170ea21afc0ef890f23aa244a3b5c93712661d4449786b923aa077a072c5110886474c47781df0e8e078c0eb808f1ca6235c8ce89130ae20e340c9876b018a039c072890f11ee239c19c8693230914460f181d7234a465c489876103ae14442c051d586a6447a8e8c08d23a1474e2a98e52a3a3393c150900aa393023c046839f0226072a1a8c5db06a146968d288ee901f0e843b383dc83c7203c47e81e323a647248ea88cea393394c8e981e3101e075c8e891c89ca7075c047808d039a394a8eac08d03ae)) (q (ReplayFast.packedGroup 6 0x16bc2c55331868e07aa07dc40b2352442207ac0fb003603d2997d24d245d4cb62fe8282a657478491891d2a65306b4057532789ba1a32992d227055e02ac0db81b3125609741ea82e0a647160c11885a90d3a4c8643e88650b3148be226861b0e3e1c3c91c922f0d194c7e0d692a6a62f4c5c90c531d82de46f298dd31301254c669188092a62f48c48f0531582f611ec4bf53138f4a1b6403953118f424c3e88092eea61b065495052c980924b22985c00b08154c2612d8080a60f1c543465305889a1c6430d48bd8f521e843f7910111794c0e2259301883e498297fd10b22414bf623d83f0a5f74bbc97cc7af0f46025a97bc7a101314bd60278402a5e71e143c186e90e894bc61d386f50e8920e62cc887710714bbe14a9108a5db0a84908430d91020c32975c92b015202b403282ab06554ba6054806506554b9e23284b2a5cb17fc327861e88671f3421952e38bfe192c30f52e1898e21043e78150a5bf13040aa526f808e193c13182dd24a60b8c15490ff24dd4b7625e84faa1ff04d487f52db895e045a96cc7ab01254b5e416840aa5ab112c31186a908054b4e045882ea5a320b43cc52cf88964b3632c861e8a27188c2898402a59709ac04052c9883e018c04152c78e66153a962c0b302e20542961c10d022200d2960d101013d1ece3e687b3013d4afe12482caa57b16c420952bba1fa029295cc06300694ade22091c6a56b1c0c30952b3a2da10528ddc3af23754ac614a92b10f5e0282958c7eb0be60a54405801305014abe9288080a55b1fc442052ab84ca0b8a926c21b24994aa6447887ca54f05fc93f52a584e20b82951c4bd10814a8614880aea53f086401a529d89161a3294dc3db0caa0b8294cc17b007e026294bc04d080546d60bf91b4a52b136c8e343f588f60fd28c6d18d0cdd4a4e3998780a52304b412d52678096499a947c86b0c594a360248063083e0212943c7c909824a1c0a8528b897a201a944c7c909820554943c011100d4a162d2840aa50718b44358832a503011c1318080a4ff02e40af5255878a495293ec039012549ee224804d091e100a93cc2af229549de20e8968a4eb16c43215273898e2292938c053013d49be92a8080a4db0a3c8f0526b825204c4195524d8b5a162a913c2af0159484602980a0a3cf01a405751b5817203ca8a9c09522a30004050514183424704897c009013d43de01780f0829b053440350e58bde0a6c317496d8b62105a494c06922c1096e12d826d0655231e03480a8917f014c3d09101014122f6050800b050122e601c924c9107041c44148b780ba4502458c10922a522a633d9226914f010489748a5807e46d2451c3df24210bee34a82fa914301144b6489f8d6a24a23e2c16f0f89226e356915090e31ad487245ab8d6a16aa2d3c6b50b4d16a635a85a887e30f7c1f843f587be0fd21f9c3df07e5128e35b84a290771adc87b46c78d621b1a362c6b10d891b2635886c8894b1adc252472f8d661cba396c6b30e59101e1f0840688170f8420542ff85ce0bfa17cc2e705f110261f08408904305fc8f34815904220523f3c8210fcd1f1e41087c6902f22c441d47bb91621eea3c8c8170f211fc640b87f08f9f205c3e747b7902e1eda405c8b91015005645c8014899b21c4266485390e2214a3e8c8710fa121de44d8876911f22fc44f4789917e1e2243ac8bf1179219645f8874816b231c05a47d3918e1f4a3c5c8a90f1520c64548830900f22dc4034787916e1e1a42ec8b7111d20fe45b88648cdf229c337483d914a19ba41dc8a10cdd20e6451866e899b21742664433907a10ca41bc83b0865202e41c8432901320fc2194807906e10ca186c80b06191eee404830c8f73201c18640b58f7202d23c4c7bb016900563c480148f231e4400a478b8f1600523c3c787002949a6047808d0399491e1ef8595007a491a930c04907fd08ee35e823aa3371af48cd477588da1dd215dc6bb0575245e1f38916a2ff1af48bf516f811e45ba8a4c6bb2291453e35c914ea2cb1ae48b251558d7245528abc6bd22ad0586047816082bb023c0ae4163811e058a0b2c08f02c9106e1f4841a88270fa420940af811a02ba39ec6bb0e792a8619c8aa086cb0bc41b247458d761d1239fc6bb0e7d057e047815e88df0fac23746d78d721b5a369c6b90da51b4635c86d087fb0f9c1fe47438d761d0a061c2f50185170635e85c097071af45c145c58d7a17122dec6bd0b7943b634f90eca1df1af487745bf8d7a16fa2e1c6bd0b8510661f48418882b0fa420a458b87da162a1fdc3e707f5100e1f3840288030f9c20043ff87ce0ffa054c08d015143a635f90e889631afc25844b98d7e12e2259c6bf096512de35f84b6a3b30f9c930467f8cfe47624b4c3e712d12256238851690d3225443451b582de02cc8da8098a4cf0cac0989265860a03c2931c8250f3549860278449091a100a91cc4d32471479e04691e6a4bf0a9c1234897854e0caa435c86b112d4976224925b87ce10b41ff49258be60a3449252598e5618ba4c0c4cf0ae6260292bc26305b149561ea925180be4942929c3c5055a0b82928c0610655493e2f7862ea49b474c039924b867626ba924c4cf0ae615428bcd179049d491e1f99167a2ce1842922c0412481490e01c92408f3f205c3cf524188aa48fe422808b8f46024a044c089002e) (q (ReplayFast.packedGroup 6 0x15640f754a58f464404a528092a9730104a29518ba3160262a5bc3cf05bd52d60c1916ea967016420454b18092107c45b5309a1fe4c22962c4c1258952be0e081bd278d52b60d691e4a95700e40299211013e474c039839501fe0b0c11788b8a95304cc93254a7851209faa52c001013d528e2f98284a94300fc0bd80928c1b183427e549f80aa1022a4ec8e307e1526e0b994998082024a361c2310b960942312c6910d85187630e84390c49525e31c87e3848616fa376c4db02c108f601a9197047a0caa1ddc7e307751bae37586ed088d0e5e1cb872ca92b005c0128228a9270acc0db80aca9230a5c141548f8842018c4b6548d87ce112422351558f061e043519154914f0f7c453548b80d2452a3afc6dd0e590aee3af83ab0c760aeaa44c74d290f0e3c1db51918ce619dc2a084b306421b525aec6370e852d661c683b68c6718cc39f4ae58d261d448c886c695c303440914adf96b22b9457085c915bd2d665ae85cf0b9a2d625aecb650b962d72a2dc82728b5521622a942f0141520e2ff8620a9031ba436a51f5897a47d29fec1a1098e4ff404f48518f4a1e8c413885107e551fe2678446a8fb013c92e547ba50a51e60008092a8ef193c321542b87c250aaa3ad42f221151ce3998646a8e30154a37d28528db508c22a546b82f248fc4935469875a1d12a33c56708a1519688193dca8c7014405447fd8ffa153c1d6873ea8c308541198280a88f085c10a84a2a7ab511c112485180aa1e6c417807300ea102c19d88508fc34f5493f44a3849e1f842cc411d80aa4c6401e83df0f3620bc42280730812114c08e856303ce024c4bf87a50946209c34e83f2a8bf06e410753258ca64c92a2ec4410c3d1f8643287e0a32346441da536780764d9a94ec4932539516e4238454a8b35154a2bc387124d515601c945382f2024aa28c7b908a5513e9608798a7c71fac3d185f3051a202c04a84bb000a4f8c0b141498fd61e8c2f9828d1016025c04a8149000a0a12a26c17f036249faa25d35128931ae42f15447842600529a8c6250c3e1bac9a845fb8bf616a2a22c78b0f49510e0dc80a8a88306e4106543f8e3215dc28d943d8882186aa1dc6870c1150e628a94378c0618042469435890e1a32a19d10325d950c61ed82e2a85b50b4229542f8f6e2132a16c843220249c2a15d2850bde20da3dcc79f10991e263c487b8a8531ccc2aa5411a822102aa13c055263300e498c54258e321452a11c831108d50869078500a83f221c22a541d8072506e22a838701295066260880aa5c302cc97054178372489aa0ad227055e24ac1ea826105b1504e01f8094a823172c891540fa2021fca8ebc13323ad50362b8851aa8170a5488087e92252502600593e6a80f0fa490254058b6a0caa89ec3df2279500e0118086a803136c0e953ff8bfe19129fec7b710814fee0e191e2a51f02dc1954809a51e20229f0c6fd0c451fc62f988410f9e1fc49f053f9806a038411453f7912e4fd60e380a8a7c34f840a853f38be6201a41bc831106d47f601e83f100e611c48fe5235892248d29f8c5f310154d862119360a7df1ccc32053ed885a25a29f5c537094210529f4c29b01454f9e2f9828b05014f962f98280a7c70d5c14248b780c6105c45b8414a7c3003c140486188f64bf443092dca7bf0ccc36253dd854244229edc325056d4f66414882b0f7e1e7c06bc0d7001201ca9ebc0b327214f561d28162a5fb010c97e53d390ea1c1a9e8c46509314f3e02a803b250a4b449b353cd883e25a29e5c82707e14f1e02e889704b64f1a9e4c32b278f04cc91453c5822612da9e1c5ef0c2109ce12f8272a78320bc9dfc7a312654ef62638806a74f01749d393aea77702e401a82190656070415580ae912f02a444b914aa7730bdc06a53b785620acc19553b589124d4a9d9c7a1105a1ea43f792852763002c89053af80ba4a029d6c0af2757071c9d4c1c906554e9e054914b026604ac44bc3a9112d4e96023805d22194e8e23684b4a5bb157c96e53a18522452a9cfc187273b02e40b1539b8f364e663d1927ca72f12ac237539581762056254846e8cdf2054337539384320caa9c8c199098e054298cc17526324d9a9c7c06500ce0caa9c6c44b25c94e2e0e0923aa7131324265848122f3214c41e4851846245e444f44a388ba128c240885110ad1ece26081970f6605429c3c13324a144969019124a70b17cc14682852216025a9c1c7330b014e061f49132a6ff011c041537d82560caa9bdc06d06554de605980d6a6ef067404f49dd826e27729bac059032e05ac9b9c09f2206024a9b8c44d0e3e124428e536f8bfe44960479124a6db107c026848f01e603e4083936b868a04f29b4c05300e54d569aa8092a6cf047c039435986b20d6c88c43f5a35a0fd29b2c09326c71efc3d353318d4e4cc2452c1a111494d862259260a597011c965535f8342028a9aec0f10d5a03ca9adc1b923c94d66055892b23c94d5e2d28406a6ab46b41f953538c064d46300868ca67b113499e534f816605bc8e0534d832a45ba9a5c40b052216843215349851217e48f087ab10814d1e14491e0a68b48e43468603088d4d0e2fc8806a65f023432585ff265d4d062fc880aa67f0f9c2258446a67b187c31187190cc94cee2df868709654ce61248074a66f112c91653358bfe192c93a53338436) (ReplayFast.packedGroup 6 0x196c38d8620a373014c989809482970c1c0a54f0b8512393a4bec16f02e63c22401c37911a5052e047814b1d5a3d7401f8803248125463928620900700fc1a2808f02ce05d40bd8f311ed6200c2ac82050aee23140478f75051a3dc41848725129707ac4874803811e110c21d851b0d561c9438e8f711eea07ac146894b12a1052e17b81192b760d14adc814b02ce05ac0b98ec11e12200c3d487a10fde44044be8ed3079e3c2c04f80531afa028c14892569e1706540d08f0b0ae608324bec289052a557c051800b028609fa401c1731e1205ac76084450876200c7698289052a55348a980070f5e052478787250c45200e0b3844508760f3c8dc8095051a3c3c18492cd0e4a1b5c1c086211006196c4be8f12a373024446e414b85ee0464adc802b0032052c93e80971afa0a2476988b184c608920a5c2f7023256ecadc83450f42440445891b90012004404f80a10296201c13d88dcab7f0a2446e54bb8ab2115a458c7a122823c2c3d387db023200b4015801902723b0408588b1032e52ea8dcc2f7023256e43d091b91e1e0a3446e51b985ee0464add95b911ba450478587c9220246e478484c102aa09f413c88072b7b003405051b9888610ec2b9818f237156ee047808d1c3a38c4adcc03f016605bc9b2d36501a94bee146809892030a2497d48fd920223f401a55b7804602a2adac6a5229956ce12182bcab631cdc0dd8552a38329bc8a79163011121b64368536814b06848e090fd014956be1a7832aab5b177c8a78080ab5705e404b55a9808e0c041338220a8eb51d422a55a785960cd416655a592663baaad1c0830bba0202ad0c053049a55c2acfc2592b3b16d4123559b8e461a32accc5672ab9565e26b854eab2b01a401a5593a29a0842ac8c51b0a2e111c3918713091247daac7d55f2b1b4404a77540faabe503c16554918bf25242ac5c0552ae51dc63b88210a3af011c8eb463180d2212c318886b086218aaac4c0630109561e02c9284ab0b0abca45419b80ae066c04f544fa89e01caac1c053007211544228843108e1e8c88086d924fa027c03981672b03065408c820aa54f02e495384dd22de4d7424a80f2aaff02aca0a557d8e5629caabdc5a50b8629aa59ec7531679485e00b9216aaf3009456e8416a5074a0ca9d557780c6105a436c86d0f6e027aabac0532ae711543dc8074aae311543dc91d2a5a311543dc923ca247015489192d1250955be8a280968faf065c0f887d72202028aab6c0bd0356057aab5c307044155a60c293faaacf062c1e98384aacb08641105563816e04ac07b556182e60542aafc2950141549e13182e28d8317e4a9345d18d8222742e88249044555763ce94a08c63212c421886b107e14e429a8195094202bc20d82910b4218c2aadc55b08ad55661e983cf0cc9517621b945caaaf01242005555a5fa238ca335553868a03b409d5551846216aaaa7c21924cd16ae2c185aaa82300f44228843108e209441686d928220fca923c5f3248d55361448094907317bc2fb8838aa9717fc226947f2456111aa74d45b29d14d2e02c9101105a4d2c0505549844a088c10d83090d19551e260816d02a1551601e83f0aa8701041f8554188464982a9fc5830b2a17c49548870a7d712f441f91010abe4ddc0ce805127d55326416910100b252cc04f84a129915186a308870aa7b113422086170a3954ee02a840aaa730a3c04a489582ce2252a9bc11309654b6620a810b125d218e27e92d910c554d6060846eaa6706e44635531a35e024aa97c71b0c3953161e5826105c550962678571284948b60bc866ba98a025a242c41d245911fe242866b08fd2b861988ae08d8f0ccc3635521807254829bdc06b26f554b601f9240aa5745043d0552983860592a93c72b0c5554960838550aa47014c3d087a522021b64050809f00ea53d407f8395045e0cec8c0552180a651440395237805e007407b494d809648dc11446c9849e2534364448188ba1202a8fc84908a554763ce8092aa370fa4223551980a649c43d694f4a233160c88c551782d65262a8ac0690829544e00b9214aa23173c2e58a90aa1f1124201550d809603dca85c02f044d542690a8080aa0f11240248402aa0b06849385503832203d2a80c545075a1d0a3ddc41709690cfe358833f01fe1eea075c0eb01be00d2a7fc07f0bba10b23e6c0b3007e1f340aa54fd8b62190c15a80690966106aa78c2f105de53c2a7dc18f0701075608381d4820b04240828034a9f30634247804d01f153de4718452a9eb00f4039511f80a6447c0504be380a601545f154f3831e1c7428c54f1831e0f4c38e837ea9df210c22a51418f9244048a054ed8f4653ae4228454a9d316541f954e78c9a520a9aac04126a953960878034a9c716dc20d47cd8f9a1e9c04c53df821a00d204ec0530139029602c80a491871a549ef47958f2a230aa70c80d11751e36020878d07e1537e35e86bb0c8153760298074a9b701ac20b54d9809603c2a6bc0b701e153562eb86d6a9a7440488454d1a6be43f48e054cf809603d407982ef251d2d6e5718b5b0b9e2da2a66c5ef100d4b0602992c10f41473639991cc8a770654250853aa9970a3c30954c9832a1542a63c17b2942531689d84faa987018c20a54c1897a202a28fc0590815146628c84370a3d52fe1d482b6a97b05ac1478096a977)))) (q (q (ReplayFast.packedGroup 6 0x2fc661d8bf09a8f57544214c3b9876351ab16c3f311c7238caad4d478f162faa5f8c78b17e21b1c6a385f900ba0ba4175914b052258b2b1ac107027158ce1838222987758145cd82e905d6017461d80a922960a442fc82870fde1ea442594b926da06b4a57c45518a54db622a8c7698d30ba417382e3147f0dac1ba8a3e9877017405486c705ca2e5461d94af18d1207e3a6881ea54f05fc9534ae586722b923d9c16d0f651a569b68968894f1a5425355cba33e572aae3c6972b8d240e0b98902876f1d5c1db48a5898e22923e6c16f0f995876226943eac0300ecb0041d186660742ad8c5752b6152a602294a8ac0f196495555bb855e51da96dc06b25b54c561ef9314816b0bb405a42fb85ce0beaab1c0452ac5554619995ba91bb0e4c46e54f38b965542a6ac6a529a94a562bb94f2a49b06c494a489f8b96227a8b3d16707e5349e0e483ab015d309e08591b08f33181492647758d7e1dd23c5d607184e1e6402083df2c3a4b9469a8d27177e0a84029878aac3b113467f8791177d309e6139607ac3a1c9422682e905d6188c2f685ff1a6a581c15082870fde212c22a8c98984f309c693d6310bfe34d422085ed0e4a113402082e905d60a8414387ed0fde209c3d4949902ce349c28e520b82ce482ab18c7252c5f1134311562d850e1fbc425845519fd309e3cc8cff0f3258b422a88450f46526413182232c4a0c1c6408175184d58b617482eb0c9e115469a8845054217e43f58286ac570ba417596298bf20a12b13c5590a352a763958a65953629943ab8a9c92a311344a85625879e0b8a883c047220d588e8858284ac43238c1f9478b85da0bac3c587b10141587e08381d2ac3b1e64b038ca4ac3713540c1851aa413010417682e724125262b03c0412c0e442caa6561987620b32b0bc7252bf95856a2d83f2ac1309ac0444537897a14da8fed605184d469e8d385389a4f11c41f84c7b809658225dcc47117430c1c07c4b9b82e6526c8d796128f332e6c3cc817902e605ec5d08bb92a8611c4b0a4bb9904e211caad8c2718b231eca268d2697432e6c3cc817902e605ec0b38c77183e314c097804501720c1c078479982e605ec0b3804107be0bb41758ba10f0e1e6441188432a8613cc2298c1f18a62ecc05c804b23f92e860298bb897370f7cb0b94452932581402987a10f462ecc5cd87c9108a556c493961317862e94a268ba0ac2f585ca5c87a3108a249c67b561787be25fca4c960508e21e843e496132c2b31646138c7b236b011409791b4ac270bb417492dea88b0bb41758041288a52624d0c9a10c8122c602388b0ac234944041560f899e58362b98516ac0b010417682e7294211ecb02560b809655aa1fac04107ea5282b04c307253e49aca6c560785d20bac14a94a6ac0b05ec904d2090f492256aa188952931580e1ef897e8f230f7c17682eb00a600f422a87911099580617682e72bff047c06a51e9830e47a29b2c2ed05ce00fc9b254f580aa53d2afec4d503121472430c17710c157ee0c0835f035e0572948d5fb01064a4404255fb80c2017c87f825b011157e60d884db2bef06040af55f5897a531a8f9c04523e557ce2778806abe304bc940510d808e4432af7d1e5297e47c2af6d1ad25310d4e1a981eaabd70a3caf4c927070e56aa88ec04908464472af3d56d065557962d28a8ea7c34d4c9f054099086440442287eb052a5024aaf55e38522484206ec0dd006957860299376917712f427e47098f2e22ec38455df851e228aaeec44723ef0fac8fb55db832a02a29ebc16927ad4de60b49378a40b1a94368450387ce121c2819204abb3169453555d7807248649189538abab0f8494555d38c86191c1d686072ba3151436a525b809a496aa26c4db2899547e27d91392a3d573e22592f487fb012420f83fc90db158c2294855833a157c25e886c8d8f017493c44a782021b1c42a84a6918714241fb849683a356ec0e888c2ab9b02e40ae529f87d201b494f55cb8e861d041d08380903f1b7440f9488ab931b8c38455c78c1e1c1aae2c6910b9e570e19e86c4876b0e4c1da55c187460ad217ec69b05f90ede19c868f0dc60edc40fc81f0e0d56fe2ed9162ab771a5487555b98eda0d343b55561811e0234712816f1c694efe0c788eea73700ac00c88b0a5831b8c8e150f58dba1cba789c3a306c91fc60b987f092fb00a401580190451252e960927c92271974955490fa85e4d7a481c4c12ac246bc04b48ef8e3a146a475d3bf10892376372872e91a700e4029939b00e9233e35691708777193ca4143b58dca14b4397414b8d4e052a1a3c3350776093a0a5c3470dad00a646e8289051a00a4469814b076a233a221d43324f90ed6180837906e60db4184891311de23ac37183370712110c1da881b10ea1c1c34b890288871d1c4a54029811e00a42218f6b02f60c1c756444380520c1c4be41e383c63cc40b98fb883c705ac0bc8f6a80530c1c01486ad0296023c989844306ea0f3cadf81e28887023c9898167011a0844103850b0ae615dc87381eb088605bc4878f748887243c789402982ce052c221843b011e006401480f30a3a1aac1ba90f526274c4c0b5816f1d814c4e75681751e6143d60b3843b0886147428b8029003203cc047808d040e15cc2bb90f521ce07ac989816f23123dd2989d1891e254b36222843b24af) (ReplayFast.packedGroup 6 0xf5413782e29a33452c05682dd00ca06dc12e4d059a4611ec6144cff825e48a2088c2af02b6524c2ff864f0c8a044416f868507b61b52655d5ed25f93266020941a991f36dc2b38dac916f156c2b38fd080fb01f4a4582ab054e231c1f4805d011a01145f89229232e04cc9e3923b04b71af420d407da9160aac46386c700ba09c4136825b00fa105c20a867f022643ca12dc26d04e2522c15582a7118e0fa4363805d011a465c45b923b08361af456e825a990701740228c81884a021263bc44d268931a60bc92dc98bb113430d84410a29316602a941098a7196c15785ff23f13116b10886c98870c1c4a682230232092403b4c0d84465254169914a981312f49a14c05823e4d9c00480d497d7196430e4be780aa4a125e1c26117712efe26084bd1ec12e9602e93f682a7131c0cc815297430bd417881629737043408394d89727012c1118229049200bca6c80f9023211c403b92632a892e3e2b1856d21a92e3605481bd112d1e2e0e180a8814f1e2c0538bea9717060c0d695b722dd2e261338080960b02e40c2804b1741295626f932684ff01748f940a7814e09fc22687250c4617b45c48c9c942753dc1f8427f9426295413f8d2117365814602427f814e2c140d682ed05d20bac02083df051255343d487a10fde1e1c13f805125412c16606960519492956053818b14aa2c140258307045200bc07c8b8788e20a243c64b05988a2e6c6524a55814e0bb417482eb00820f7c0d68c9d14aa1ea43d087ef0f0e01440578291294d2956020954c9427284c0538a55089a1c9431185ed160a2e2464c4b058c02180c22085ed170e2c145c48c45181a31b40b58ba526ca24cc0f0879c960b1804301844103222c14a9e4b878e4a11340c495fd08e22c145c38b8985d20bac02082892c4655325c3cc0d18da05d49044b0585ca4dc42448b8f0d1929560538a5519fe31dc5cd960502f2314c5828c1e970b10dc585c4410c452c160c28c990512279252acd21173647f462c80a714aa06149fd80411492320caad8b01870e553252ad605181a31b40c294b927f61e8c65588452ab5284e30e8a130c3a51740538b051736581452a8b01188929561738181035a4c7c0b08c0d06de2952582c61d0e4a3294580c28905d20b9c580836f1609284e38d87250dfa284c68e8cff18ee2e6cb0294b902f2314c60f87a7030a44e49fd91f51a09284e05382e7142658145248c6d18120c1c52ac28916012926a2b94b894271c6c39282e7194a32046a583b105122c2c1ba8b00814f1e2c0538bea91c710bc20b415b837202b2053c15b014e19645f388e307de522c2148a13074a02b2509c2e91495238e0208be7014e1964327815b2916238c16c8249170a098412a82e5065601948a548e382b6029c3278be705ae0efc1e788e3170e452a0adc0a70cb6193c32c8be705a60a9c15582d502b60b9417488e30446485c180889d17162e245278a131492294452a85cf0ea235625c4c0a9147e06b433d836482b70ba4111921706020c1c0548195174a2e340ad89eb07021c9462e415b832a2e945c682e506de056c5c48c53065658ec0e38b9282b7075c0ad4ba585da0ba4020816b2a62053a5c3c2e507be005c012805100ca019cb058221288a0c040ba8b870655238e02083df191e2e949b685f911c6211422687250f46209440580932a8a12ec9054bb98602088a5cac0b902c92e36020816701261e8c42294af038606245c9415b8386056c5c68b938082317404987a50f461ef44228bc3177e580460f4b8d889a4562475c8eb08b12e2e35d8a3e957348ec20d4a3f92564ba2053cab905ca0444b218be7008218746348725147e092416f82a7055609845c58041014e238a5c5c2e5118e2e2c05440a784920b94053923b036624ac8798b8c91c72e944718c76971701945c2832a95730f7ca2e861d0e4a2ae4b20946328892ae630e8a3f15720b7a5c2cb8517262e548918b8a947f0ba41738a3e9573187463482e50222075cb218be7054e0aac16880a704c22ae2088c2af0bfe56ec93c82dd05be02b40888349077e43ca471cc811a322e6c0258c43017206145dc93fb2a8a238c64151598afe146a5dfcbbf176531760bc817518592e3620d8b8c9573092430e872505ca317491d8ab9083618042df4ab98c3e10d430e82490e4a02341728c5d2476106c56e90f322b200d40de821f00962ae40c9837aa4771afc089832a98bb0654172804118ba2e3491d415786fa055c1c254498d7a51225c6cb85171a562c5c55643ac0e099430e963f86ea088a62ec2ed05d20104b1f80930f421e8c3e48845029e31744938c52ac835904b1f4bc3977e114ca2c856d1a952efe5e1955b177d59060b3817902ea49fc6164ab985ce187c30e844d157258fe0bc816b18b92ae61b8836f157158f62268725031e24da9efc16f029d096e02e808d04b601f49ef4d19990258146044bf1825648a25f3cbf1089a1e2c02087251a322f9c22a88450f462094311809307e2110490556378082585268cc05d2c6e2fc439282e505d20bac02080a922960a4416a8d192c762e342fc82870fde1ea40498167070a4ebc1808107112d58ee226862305221134b1d4d1980ba452c14896370c9e2fc4392844d1a32188cb1dc2e905d617b422082870fda1fbc41387a9109658e6a5d8894ac6f2fc461dc7250c39)) (q (ReplayFast.packedGroup 6 0x228c849826b01921e34238908f029e3bec18381912cf1053e7d68047051e228c849826b21220104a9c87a70fb61e843e4817527ae3d740c4814f21320894a7b802f2699053e3e493d71eba0624849865113f5046e38e936481935bac7d69095051e1e3423888a321260104a9c87a50db21ea43fb888b19f233f41f780c91bbe02ac96e811b20ba01a4b0288c729165a3419582910a865864166917721320ebc37e86cf1c51046eb4f80552d250326b759095051e1e3423888a3212633e467e80c9262a3bec183826b00ba5434ab1813327510326b758fad212a0a3c451909300ba0104a9c87a5104e1ea43fb8cf919fa423c0648efb2ad642649d096188193423c2678fad051e228c84988a70b22165c3c680412a721e9c3ed87a10f921ea43fb817508ee032484c81690ca247ac2b89641258d032623b85910b2e33dc67d8fad2c320ec414882cf015a08bc0ca81c303da3d7408d833b01920d640a74169a11e148467b8cfb213215bc8f5886f032a070c40b8f5d099605a2b7ec05d220d5bee6708cdf2df301745c49358adef0a24a0d56f580825886147941aaad7012c02091eb038e0724115956b004a5882b79c18727f55bc638e857eaddf0924b76c2f704455bae1448c98a71313049c456e99dfe4ef475556e783064fdab72c3d30302082ab44c0b72d115b7eb6f8f00aa7f165c02a882d0862527c22e953e9ec3060c26a8f60adc705ecb70c70323154c869908072adbf418c7d994271bc95b769c591e6ac9359243d456db87da086c01a56d982ea05ac77f81c31d555b5e180832a8bef17dc2628806adab13540b2539182d64e42292c8450a4a18aab69c30106a945168a2953890730104a7445f58bea20e21a0c34106555b462ea8660ad9f53b4a0956cd82922112b65c16b02de3b22b64c069082e5b1ea458243273d5b1600593e4ad8702ec24a56c18ae6133c8fd46cd8b621e642b984cf095e12a42a987390c761b32b5fc1b9015d5af631d863f0bc55aee2f7862cad73457c1b256b7860a03d2b5ad0ff04e60202b59c6bf0d761552404c5f910115ac620b88c70b6a06dc0d996af84e643fc04446cd865608ac36685e2ad5b06b4a5a45258a4a1142b55c08d07d2522c46381b7125608f412196a98eea106ab34c05d1712011cb34808107d23f4446382571d5e24aa5c4c047026a2e22b53c46521d203c2b52c35f06555a8e14893e4ad43047c77d569f80aa5a769b38efaad37070c2a8553f87be20b4403953f08154f6601794d8a23717bc405447988f211cc88d4177807a047c97e847b02ee4f62b4cc00b29455a5e1d08742ad2b01cc03a811904925432b10d62127515a4e025807500e6092408c950d060a4ea4012956aad23156c22894c1108920f66048ed6899b133441e568f8ad2400a42cc83b10b25182b46c415083616c4217568b8b76106a991c055007a2114421884718b2209441686d92a8a0fcca9d932300e958ae23d8fb888bf0a2cb15845ead1302e40e7515b8eea03e4079834522b55a1e10d858aad0b1b3c2f156838be6532ab40c0330436111c3758608a5531184954540d8ab636ba8bcc4cf2819120622e9179090159fe2f78612acfb15c428a567b8e721beab3cc227005e03e2a44c0f9273b00bc114532181921e1a8c6c167273916a62c193210b51117e2f7828b052e52444038613059a569c31786e308be4634a44488f911e21f444f5677846e4e7ab10c191060e0fc4238962101f20d3ca85567582720202b39cefb25fa423a9d4d3b7015e091c9d4567189825332a57d4af08a14f6e19093da8c2b222c30a566f910a00143f493e6acdb0a5c51e566b84264f92b34c08325961092b33c0bd0069599617782f3044d598e2b4900eacc3010ca74565f916621dc2cc565da5fa42dab2dc5a526d95966022812b016e03cab2bc26704ae0caab2ac4910d19594e0c28162aca30a2c89082132ad52b5616482c515a9593e083832aac9b4ef442152d79086000496b564b825602dc08b564990d64db2b23c5ef22cd59162b19184a80b10844509405082d59062a18a80ac770e8c15b56238426089a9b6c5f926d958861839502ac0b0724b00c2b323cd56de0e195b702c946f63ba8034a22b0a2c88a416982d246f227dc4c109f557b6148948aab770a5c31744fb82da13eaa9ec107017a45baa98c2b3039202baa7bc3b10aca07c2a5fc4c1124e52bea6688428457096411554a7924e4a1c4215463817a0592a2bc4d50a39091e2d98246a87b02e40c294d8a7ef13540b04b9589b62e529fac30702714e7e46394bf29154db614b862ca6cb062428c534586ae0e0a99cc85d11093cce26a939e9d5f023402e8047232d273e15580ad073e0b7a3e2c7c5139e05d40bd8f32939f1f144e78eaea64f0bbc1798228a5d709841828222a5d3014499c9216a27701040b992a12276026296ec06527e94a86260817309f9498e35d86bf0372155a905c307031647f2904c3e9085223d28fec3cf070947d621b943ca35b012c8d68223292a08a412a82611ab20bcc51f51ad85de0c14975832522b3019c44b512380d2231c0d988969fa31af435f806908353d860d681609a331964132944904460bbc68c4e05889a1874a9e86229b6f119424a4d99813246b41f84d59855606dc0574d4b898212f46cc4d218ab6159c7024d199a320a9c1558a3f1a3b) (q (ReplayFast.packedGroup 6 0xfbca6d9703084e5c14b83c3cf05b15c163a382ab05aa088c3a18b0726622c6c3a88b18ae0708b47e888c7291606dc153822305de2f0c51f54db84ca485ca2153cb855e056ca4994df0c8a4c9434286d488a3158422851878ff6461a686cd7d289a3652684c5b1257a536c32089a109661a0c36a4bcb8e0659fa55ac291117925b63d591e0917343246fb948f20e916ce2f285eb289216cc0f586790655228e0ca86ec8c2b18543d4486fa27213fa219c4c708664d3a3f6c265008e50f2116c28d11464f2c14687ed12da21bc160804111722ad46558bcb1a1208b40c78c9921392f2e1e7826305b20aa4156941b1162343c6858bca9a13506c6f24ab5a8363c02116c04107be014c8f091b9114e1e343d087a50f46165c36c884500ea092419d8223113a34240679321156a08b43644d0988aa3c0245cc3cf0582182c32f9527283637946868d09117242aa5e5d0ff004a4a025e4cbcb17920caab80d37b095e106ab7fc11901b51fb614687eca79725b474447ed80820f3c0c5830706f60d5c02585f3045200bc10980f9050a11c49e587ec813b014c9b491d302320924103809d05b1513e029944ead8b1aec32356ab897a13e2b51c75b151938be717816f1c3559ce1839672ad3f0dbc0b1401d805e007407c56938f361ebca55496d851a25b2b46c455285e028ab40c0b924cd59ce9ec960a954b077c3f5861305061bf41ab94fa92db0104a0d886f21322a9402380412cd6506c32982652ce60f3c16c82912cf225b42f7822504265a0430996858e06423ab40c8850fd24f92b3cc2652c6559ce1328aa52cd6194c305850f879e0b640c7804711624e6c11193270436086418482bf06460ea41d19239041a0e042879680954b0a3464c8aa504ca377c8f087a122020f3c908829105b122e645c91e0acd70f3c955565180c64432b20c6b90d761e0ab0cd19721fd21be437828d2c0b0104a8695898082506c849556b80c61092ab1c28d23c122e602987a10f4a440436c809f014222e4039553f8422041c106550d8be644f2850d08f08f63bea4b6d0a119563c1239ac65d0b6225b4a6d873504b953de15088bd917a02524b6c65d12d9532e52a8164a8af02543d487a10fde4404a2b549da93a1152a2bd6c501414f5e2f285a10a3d21be146886f0cba0f6ca9393d6a87b1084ac453d79932377a9d8d66b044d4d9632e9430a55f43fc957486fa6ca4ec41468053008247843d286d90f462114413878d08e211544379672a7630a349d893651cee0b042e38041012a189c42887a90fde1e34132865d0be64f5c14882810426582c70e847b1d094f5e02080950f462114742955b1cda3a1c2d89472a7630a349d8804123c21e84880941b25ed4ec61468aa4a7531aac1115365851a48d24b6c5b112da17a4a6d806d0d9e0cac39ac2ad0e6a191a04ec195052202729a6c195041522e607f8395054622e297bd2ed212d21460208850a46b1e34910c47125292a9602080950f46211422a8e76912b1e8c412889491770a3404a481782f21f3638192208d671acc35a862a8d9b13540c4851a8adf361c23d8dfe88ef0c1ca1e445f830e515a1accfd119c5092e0b7809281930324804828d019232647fb419f81723ccc58296db06c648d2064d6eb212a0a3c2b780c92dd601041f7845f19fa33ec67c8cf71bbe4784453878d11461ea43d285970b22424c3f786d9104e22ec77d967308ee092c034968d0d9a42443ba96ad1eba49cc2638195033e1f348f3829127ca002c10a807302420d62366c0690372581436696be8497377c14791e10f4a209cb398efb0db21e84416878d114e33dc67d862700820fbc1ef905d084e48f402a824b00e654fc067881721224ef4a4f88071eba14c40d681831549205e14791e10f4a209cb3989810942205a45dc28f1bbe47843d487ef1146424c3c6847119f233f41f7808d009622ec1f480692d1a4bdc3ba803504265a8c8a552f780d2581425796bf276e08ac18281312a1922ee14791e10f4a1b643c684710082417402a886f860e5a52366c2b10d99205e02095390f4220b4a4f905c88bf15bc06496eb1bbe425c14791e10f52222c9e185910b2e1e843f7886b0fee33ec0eb83df08be1e322b7d6eb212a0324b758041051e15bc67c8cfd2df2591c84b456fadd6032467c8cfd0b2a424c2b791e48c1b05bc9de92f68adf01745c4804704d624ac265c219044907b602e8b89008e4d6c1f48fd11d5e5aaa0b4d48f212d032602096eb1f5a4254a9c87a50db21ea43f7828f0f1a11c4064909702d2377c0f68efb060e4ec4b4a41edaa721e9436c87a90fde0a3c9d8936682d35bac0649097212a0a3c45388a321261e3402095390f521fbc13581ed1df64c540b441ed808e594484a41699f5a0a3c02095390f521fdc44585ef299605a42c885970f4233dc67d83df08ee07b484885f70e1107b684790990dfa11c41478cf719f615c428c81891eba1c2426586e30f9905a614b9618829f157c45d40c9add6425414788a321260104a9c87a90fee33e467e83ef0192053c05581690ca229b421380690b62231ca45968d056648ec089822b2d0905a68488fad07de15fc84c96190aca0a44533948b084d053eb7580c921223eb484a828f1146424c45380412a721e9c89c87a1291e41740a781790abe12f430695d4829f5bac84a8047051e) (ReplayFast.packedGroup 6 0x354e0b480411c0e354c6aa8db09adb59e4642816900820f7c6b68e9d269a024c4bf87a508e21b64621534d860e05ac0bc8e331d2237c623b91e90e4a0f5c0ab4db183ce022cb4941e78082076422981dd83ba079ca274c8789d2201a642c041060e59e46f88e411b62321c64296930f46024c0b38b929be3062c1838df0a68b0104b19824929b937c65c98df0a5ef099411152a5a6d2114c04f81190ab24d3294dc725089a58c48ff844108e2589c509528f84f6201a92fc67d0929362e6c58daca48f196461d51ff8e4a38128b3c19d2269438618296229607011404293870111229e998822683370e843224169845a0ee40b482632c664ebc5e1963523c905a6146960507720a3458190e11ece010404a87a1105a44043d487ef0f1a229c2e385f3033642340b4905ca1c339dc14683b904c62c0c02382250426010404a87a90fde1e8c42291ef27ca0a4458a8e8ea15b05d404c50ab830a49fa2f4c6bd0d7217a2846c04129ed3e0e1e882e29dff2f0c09c4c8380fa320a611cb9b02792b46032839f15a1307e1f88471183d216618393448337016428f94b327ba066c9bb8858983f012c1838191291130160bc81751afd2b46a248ad09637012cb32802500ca47fa568c22706830bbc1a0444f80d209542dd925e8773113c14683b892270924b194851812a1e8c42287a1220246e493881e108a5165e0208175023e24cc3d286d90f7a01dcb778c048b23062490e916e889f3d9c6ef844f1ece2c0c1468591015a2c0c1468f670522099402080950f4a1b643d487ef2c664f94005969c8b23099402080950b22165c13287a50f7a1b643d4886b0f42171c160804107be58cc5e18b1525d2088c17782f712263c1c58d88511e0a3bc432985b115a2178a58dcc251dfe17ccb74938b0d82168492f459780820f7c1538291012a1ea43f787a12c662f0c11185f327ca0bbc0059319184a4e2cb74459184ca010404a87a50f7a1b642c882af048e3e0a2c8c041114e1e3404a87a10f4a1b643de85910b2e0f7c84681c30a420994b198f8325d2088cb6c959d05ee301460f8c231d563c1458d8ef0a11b010404a87a50db21ef413282a71f071484b198bc304465b6417782f7275630146124e0f86ae5a6258dc055299a4c649c44b17905a1e8258ac65d10392c0e7b3822d1f592be6057805126323bca568c22305b60f44998424780ce091a489c175180922be182928e903b0f4416d444f9ece377c7b3844f1cee0a34020805323c21e9436c807504921e8488092f70ca60b720ecc8451086211c3d191010db249f493881d926d11dce3d188ba8ecb0f44489444f9ece377c148828d1cee22fc8f043478e5248943a88753150508b6227822d068e0fbcb34444f845a0d1c22791f08c8f0f6c32e92a4889f113c1a382712c4916ce0c08206889f08b4153834704e201746ac85b30cba4b2c0238b89025a599469f832a868f113c116834724f2014491381b3055e524c055864725360a3412482610be601043b9913d1791191e22785b3051a17cc856444f845a0d1c157844f04ca4a6a227c22d068e194c14682af02b6524c2d993cb0c0e1b5432386bd264a326468f4347851a0d1c1dcc3ef085e28921a3c5c7068e0a342d9822d058209949b2804107be383c2f9809510a21e848469533118e43840d693bd1f050d1e227822d068e522c020828d15a217bc2d981d705820fbc923842907b65c1c16f8b0715f2455c1c583b9162a459c40e86290b2e22bc58d876516320ce4362444f868e0994b834347a1560a341f78347089e2c5a568c5ef2279113e1a385b3051a42ac923822d011a182c1f783e92a663f4446381ad298a448c34586850d1253c4304844f09c2111a1a3c5b3051a42ac92383db045a0a9c2f781d7058201041f782d322ce165490b94432e06170c2148b1515a22c1c118834707120e3c58192f11635491e2f790ad8082459c2ca8c99215942ae132828d26ca09942f785b3045a01041ef9217243a510cb198c99214e3c1c655860d21465ab47b44d0f82fe5a022d9c5b3045a0fbcb3485b31ece0a34855822d008254340558d0f1a165052855c28d1ece16ccb2390ab248e37a2b23c5b31ece0a343a3860b0cbe08b402083ef2c8e1654b3f8b1788522c5ab3fcd0b1a1e448c130962483db231c0d981ecacd34e94a6dd669084a04b40f64f6780822a96146941a8d930cf436445b3954a08b42d986c704e233fc1468cab1e221c0c02083df0bde59fc8c588851112201c41384ed07e116ce5528747045a0fbc132828d29b63d9c2139705055e489c329949305c206cc1ea85b29ecf1c0c1169533118e522c0d682af2182157489d8c991ecd536e552828d19560994381822d07be17bcb3f8c99110a536c94596331dfd2a963a3822d07de099455282af244e1b1c329949329160b840d983d5084e16ca552c265045a0fbcb82805d274a59a40238d59025a5994b8685d3154a497c69d96b4954b08b41f7966904ca0a34b84970f2e0e17bc13280472cca5c34096805d1ab20a4415382d524b25ad44488aa51a055c3e1168265008e599402e8d5926b6341c87f970b854e5c1ab84c2652e165c22b86c05d1ab2512487f82a7254a07ec057570b8bde1144425886b24b20a44b835709845a01746ac804726b60994b839327054e34a487f570584ca58941168265051a))))) (q (q (q (ReplayFast.packedGroup 6 0x24cc7ce423d811a0aac11e5547808e5992a6dc50f274a1094a4582a70556551a9c4c17927113bfe77f93a507de536c77f83cf2b3605a413882d9054e34cc02e8d59275e011cb3290fe8b6706b42d9565d9812210ab0cc07b2c31590e02e80af03f60b829e4c3db0aee084277fc16923e20a9c155959b275e011c1318eff025604ccb328d3306553bfeacd8169212a4f249d7959b02d2590c96e8efeac87590c78756478e562a1ab21c9330f4642fcb15c84510d94f26acd88be97e32fc49e455b982d605d475955478a1e098c02396652a8e4eba702c0410f46209404983f102ce3812acdc263008e47c49d793a50a1e599415582a707de551aac4c16b02f23d7aaa3c4251fa2231c0838bc3065554feb158ec0aa4718ac2979356a7bf02cc9ef54f782ea54b2a55c65b1f051b3639286cca913150c25947138e26566a5c7c569171d51462b5909a9d7b3af40ba816b1d51513e0ba8f2d82f23bf275ecf2d02de3af28bdc67b22f5362e083834b0271308e0c5830706f52da61838c2296c7362c0bc816b1b2d2b8e5b48b630b9a2b8a1ebc16702ea05e40b58d7b1bc2364c183872523d20f5c23b53879bc24c546bd4c238096308a952c05326cd46e6897921c813b0274a2750afa802058a6aac263242e088c94082f72dfd079ea9f813a813b079c04e92a5248a46e245fc1691f7d0276020809d01261e8c422816908aa425204ec09d270e079c68a816f2372098c0b4970728b60a44b4681952cba16447b8409d83ce05a49c3809d117e37ca688c223243a5a7a04ec1691be6344402080930f46211422a81691e064c5485b804101261e8488087a50db20f3c0c7809c9a234f2c8dc83cf02ce075c0b4804107be42bc1f88d11186630dca288f191aaa13cc2299521108e4f5c36c94dc9a23014c688545180820f3c02981692aea11541248843108e440436c809f26d2065408c859104163acc2b981a11e414d16189813aa25f098412a832a962b06bc1af96e683cf239c0f38b15270d310e0cb912f2a8d2c560b4804107be2c549a2809312fe1e9423886d9188637ca9a2c307009605a4020816717264d143cd882518470fc42389488972736cc0bc8dfc962b0c1c0b480410322307cb19882b049209843d5879f29ba024c6d9816b1b3a47a4611847683cf062c473830702d22e4c6f9411b962a046c0f3945086d30da40b254519e1a4c5485a5447874653ea58acb150236424ca22c0411be3115442287a30126059c6f8529b87e238162388e04962b4a6c08dc50f0235090611e82410655143e32c96428243088c90e945d2d3d046e0b4909503ce34540b49315216e079c09093870a1e09c40b4804107be4a944bf809308e21e843d19101108a114c2ac8fbf0ada433458a811b05223dc4990c19701454a9668a816902ea3efa287c1e70242345428791b982d24252287c2712c4a09c40b4865308aa2114412850f2cb904860b48df303ce04849c388bf80a605a468a93191f7d04860f38121270e075c0b482c11be6010404a878d0f4a209c1f9869d0db21e841ef91b900a6537419d88bf288e4c8245fcc33186e548a090c1e7270e05a445f945102423c0c98a909e8243014c0b4804107be0b04952935512fe024ca2281210f4630dcb4952a582d20f3c95254519b0a4c546fe52a582ce01041ef8053215e0fc46888041186630dc78c8d5509e65144a55412181261e9436c87a10d3a0482688c0cf01964da488f879b04ee005245fc169117e3442090c05311a64da49908121288d34460208d10a15f014c411882b104e44043cf8847254922fe45f81691be60f3c0b480411a2a34c4696969304ca209416d83f10522033c88f4d1582d23c3a45fc169008222fc688c0930f421e943d191010db2211422a8d151a2252ac6f348bf8ca605a402088bf1a2a34446f38f03215e0a84b49911f104a50f606783f0917f194c0b4804108aa21144218847104a440436c83f1117e05bc06793691c16367415080a304ca38c60ca8590917f36146198c372955079e45f81e72b1122fe45f94f71c62079ca1e82710cb2187402080950f4244044168c9920ba442428f82910b420b6cadc85e2a87b09c4022943cac4715b483a54158cb2187430f92e505c60b7430095b91706178a45fd4f71c62079cb1188bf1bbd4f5e19d80532422027c1179414917f01048f087a10f4a1b64a6e8249105a196445f83ef084e4f5c82e48bfa3c21e84880865925da425c2ff9275052222fab13cd211bf21584700562383ce3262b06c2710cb25892b02c61d0e424d42718ce311d115676267818d2c1938c60f394f71c6239dc9238e85008202543d18845124e38f2ab5c6fd0c3938c60f38e3129ed048e3e381229c63491c73b8041012a3a143d188452ab63a1ca268e310cb205cc0c58ab2aa1b110428e54f783ce513e0b48c99212942362fc908ca82b03fc1ca9180a79705a46f943d787ae0e129c4c16b1ef14e1e0b48e8aa6cb02e49a6c17f01e14a6e0b490c49ec7135c2ab4e9d9f9205cc79a4df180824a6a6d8c36f01f1366e21084149adb04bc02280892ad602026aac7af2202209442183f11aa713cc2294c858e3a0e120f3c1e711cf098cb1941e7acf232146b681e71bca239c48988d291cf075c0b3816b02f258cc7b1909d08ee54f447341e79aa649140b5817903ce366c6fd83071be1) (ReplayFast.packedGroup 6 0x3afc97e8fae962f01545b3885d00fa2c5c8c693a51e022f9c41a879f2d394636202947d1f2d2c5e5b3885d231a3afc7808efd17ce2c5ca2a518d96ce21748c6930b274b4f3c849530b80723ecc7d78be702f620bc3d192faa31b2d9c42e840500fa3bfc9e796de9dff101403e8f9717963ed25b3c85d16ce1f32758c04f185f11241ff4b6796ce00e402a885d185e143c781828d012a1e9436c969c985f509c5b3c85d1f59225e26d969a90bb30bc03e80411dfe3ac442e88971be23014922485d9d6221725b2c65b17e12cee39296311876180460685bd113a2d945b38adf0eae0b5c59d4eb1a8e23ac47cfd4271e193b1e3928e049d6351c47588ec69dff30bc77f807d0772143c6f94eff80fa0ee402a8eff2632143c7874eff9d823ac622a8d8b908a211c3d188250db249f4aa280cf29e9320e027950e985f30bc6418c849a5715a4aae489788aa21143d189331b06225c6c24cc1880a2f2a642c07d29ee35f2266c6970999320ea1394711e1a00e4a13850f154a3c3a617c85d185e314601c8aa51f7d30bea38840500fa143c7cf8bcb885a4cda366c44d0d99221ea33888717952fc638c861c974b133cb3e4b718dfa57f2449c65b0b01217603e8daa8fbb066493946c190d61b023e6c07d1bbd1b1e3dc84548a4b136c0e1815e86973ed498c8f028653070c5ca426d898205b43e641f380aa50aa03ec6c700fa34ec0f9807d274a1b1c136841f20e507ce1a581f30fba01f413193af0d8e0ca4b7490ca86530ca41a5808d00ba5ad40f9807d275e098c36396ef0a4a3f021a5c07d0d8e3bfc0f987dd29b6416a0f9c07d1dfe1b1c1a58ccf03e51f76136808d00ba5ad45d2826d06520f8403e86c71f8214949dd8455108a05247b94525a18221b442287a312663c42194c07d0d8e425a136d6d900fb01f47e88ce100fa0ca42928d3304c609b402e95f100fa19f433d86710646573c24c921d079e1c94b56836529f51496136807d1fa2098c0238eff00ba320468c8cca86530174292911d0bde182c1f0826304da4ebcaf8935b00fa1aec35c86c70652169414687dd052202bcb2181ad03fa07ec32f877f0dfa45dc442888d105a2174a6687ab250a4d5c31580010a5e4bec617816f18c50ca602e8525223a34ac03e426d80fa3f4418b832904c64ebc29281392dd2224c6778cdd051a1154a0d8845000a001c3d187eb27e20524b148097097609b46284893a75e098c292807d062e0ca409c96e91a66017403e8525223a0c5c19493af027233f463f8455108a1e8c4498897851a59a2449c28d2b5649ec6a147dd8bde18b444888930fd620c498593e48a4b330403e426d86ae463203ec07d04da0d2e9d7805d1ab2098c9d2808d07ce5c2cb0c426d80fa3bfc65e81f3a75e04b402e8b89112d01f69d281f304da107c7d393a504da023402e96b5083e07cc03e8263275e11545f888450f4624cc779426d9dfe3e640f9807d04c63bfc136834b1906115442287a329b656921a5ceff0fb909b61318eff0bde115442287a30fd609b4a458291051a487ca0d426d926658cc76f41f3a75e098c02e808d03e65ad41a5826d0a4a5bbc7dd4525acba52ac7df426d811a01740f996b504c64ebc5f8807d03e6023402e96b5275e098c13685f916e25bbc2924b7184c6011c02e85a508aa212c435862d0522362a292c05d223a42f2136c07d069607cc1f0852110da211442588430f4621ac41689330bf24d0460493bd04da1694a91426d811a0174b5a911d1e4a3ac478b844b04d90d2e0f9808d00ba5ad413193af17e22dc403e81f3011a0174b5a911d06962e947dd434b8bde182c1f093af0d8e0a347de85a52cba1494760803f0c1a4bec79881672a7a04e4a62834b068a321432f4b7183e6023402e96b5223a01f413193af16e22fc69e3812b27762fc405781cf073e0b625b8c455108a1e8c499828d2cd23c320f9c263008e59940f98405274a3bfc21287dd8a1e410a0f9c3e11dfe07cc3ee8ba51f391f7603e8eff00ba115442287a312661f749e3828d0292025c7a68167109b02e49f147dd8f46566c3c581491d4d07ce03e8eff1f324ebc08c82631dfe01742b1886d109a1f745b88bf1015e06540f983af05b12dc643688450f4624cc771407da74a2dc403e841f20b901f65b88263008e4ebc77f8cb9203e3e5c463948b00fa58d4148969929b60d1401f8175206e4bec14687a927631fbc9d856e9ab9e03b41114b7196e25ba4046805d2d6a42445d2cbc317492fc61318bf0addf2e941a28222a95747649d3d5cf090e42b69a9963096e33eb4b7785a52dd2017488e852104c6011c9d786c7215a0a3484a94ab178658cc11290990afe04e456e872b0aca0c843a18b70a15b023402e96e92d6a5bbc9d390aca7774ebc099812b011a0174b5a83e7008e4eea856c5f90b4a0f8477d90ad0f521e84435882d2a46201a6c5cd8b015d5bbeb74805d223a424ab74ceff205d42b601f90ac9ec30d5c7b04cc19dfe3302136c05d0d9a15fca55826d17195b6677f86c720895ad61f38049232d5a7e0b580932c571e8cb1553c7a5ba2e9418893c6acbb59747d64bf1854e0aac5f8565d87c23ee4b2e955aad333b84a588ef0ad2705bc7ae568186fa0dec3928192acff020418996348a4b1ea43d087a310d614944034d8b8102362c16c5669a8360004a37559b9dce)) (q (ReplayFast.packedGroup 6 0xdc01a415382d6131c0cc856300fa0abc8f38bb107c24a1c95c86450e5214e443387a30f96202c04b827d02a54ae61f085ed0bfe4ef45e687a11f654a1e32784572d9a2f3287bc16b2c5649f27a3c07d17a2016c5d841ef993e07bc691955b108a217c3d1807d1e8e43dc5e694b918d22eb48dec4712b9d43de3d184bd27e2001c45d4f47993e07bca2c8d229e5f0abc2ff94769dff01f45dd41ef80fa0bc417a8f3309aa0ee40b281951852059c2b1803f01261e9c3ed81ef023e2eea6ecc03f2a39375e17982f507d24ae26c8c4db2b6d320e02e96b493bb136c0b247cd83120ee23b9c5d7083511e609e80f0877313545d0423d84ca2fac1bc822283eb11349a8871f0c3900461a5801113ba08f40fa807d077211e493d8dd702f2249c42288432ad21e8c6c887cd012511e61dc945924f641aa1dcc07d077251640b490232de63d1c0b5924283eb08f44ee8011069617bc03e81f51bb221b442287a308f249ec6eb81790ee6530223cc07d03ea0ee60b48dc483eb516401c83b924f607d483b43b982d200e40fa9024847b0ee464189dd0022189c23c83e9011a01a40269197047911e603e87cf1dfe55a40b48d8f08f2372a77fc07d2de605a422a8d8f108a05ac241c7a31f650ee6641801113ba01f477f83b9090621143d1927b1e5e2d8c7d94f2f8c4e01f424188450f46013403483e9011a02e401a8add08363cbc7d9c28d012d0ee677f803924f659141dc4f2f82ce013403e915b0916378277fc62700fa012c03483e9011a10bca8a9579237911e62f7847902da529a66bc00d299927764ee834b20b932163d094b8847b01a45ca960b15ba106c5ca8fd107d212bc11e4b9580d23f4412a82611dfd0d8e05c83632ca5277600889dd009a49ec6428b9519ae562414683e9011a01a48cb8fd115664fe45e182191dff4eac0544b9580d20fa404680b903864fec5ca803502ce0d5c10993849b271c3439b4cdb80d21e2a642c01113ba49ec2bd882f190a335e1838c0c990b0a345904c83acf200424eec169205d1cde3c287810d9e1cdc195484f809600d223ec471160907d60fa886c8023004423e8c848f9b001cb38414f829e52323b9c0070125120e4368dee88fb1f3c0084475883a3ac21dcc45703eb1dcc422414f89661a0ca1d401180223bea06ac797109e120a008c7cd13ba0ee42f7834b1906336c66b817512661e8477f905f002241846c980a900a24c62008c9330f4e44e43ed87a50f7a1b643d081750076047c2f78c690abe4a2c0a7847508fa07d41f2800d00221c043cb807101aa1fe419a90ea9dff01f4a3e4c839906047c0ba8eff118e01f409b81c30326275a77fc11f00fa04dc2bd89df105f20bc8484e07a5ce14722c2c5850b7d320e1dc811f02ea24cc3d287bd0db200ec06b84711905379602780349bc312cc08988c693bb01f46ef89dd1df5373624c891693bb0d2c4ee905c9b2706540e192871ead27761dc841d023e01f44ee4b9399f21a3259dd0a30abe429a417c55f211d0ee603e882f0f9e0ee2417c1691b910ee6817807d077111e60ca88c6869701f402d8dab069611e49d2882f157b1154921884702ce43da417c3ef00b60d2c7d98eff03e620bc93d8fae905f12f42608fb12ad23cba23cc05b08f24e94a388fbc8f9f0a34a0e447980b60d2c1f08f9700724e947d98be7105e20949a08b69183e06147d784c11e5d0d6eb38884280b7016c59d834b080a01f41ad967908f24bac3e78455108a210c3d1882d250a0004049923117251f3e9188e0688f3115442287a324f60a34b3495ab1bf50f5e0c8851c86b72cec3e6405ba74a0f5c59d834b00fa016c9dd8dcd1b9611540bc884510861e8c416947a80b7101403e93a508520f5c59d834b07c2189c5db8bb31bc2371c6f28179009601042d293af0bf22af40c28d9309824d044038841105e208c3e7928526ae550c1f9800900b6163c9c8815506b611e21ebc34b0096101403e93a508520f5c59d8627275e4f3caec8dcca79f4eec1a553c79c0a53aa9ddc04108aa40d6922884502ce20945b443d796760d2c202862700fa371c0259035085237940b485a51bce4ebc0c883d715794ebe8ab918d95ba089281ac07d02d2491c6f34b3b869640d459d945928e24e948c690b4a75b51249a94b3ba06a2cec9d2947120814e96b3c834a9e9705ac7a5538780724c2e5529042a5d710149f6518d880a01f49f6503596760d2c03e918d080a59e481a92318896496a81ad03517ce20bc41a87a30f3e51546d481912061463659d834b231a48c484f967928aa42a43d0882d17cd48c601c88bb0f4220b45f396792125463601c918d117649ec81b518d83221e9487bc6d91b5300e4183804b00aa48f40398249023235ee87b960a96cf00f4a2d8c1e96770d2c02a8b3b10561e7c48991d296770c1c01e83f116d211c40b396952462526211ec04b25d6089490b921d043208f49d64b1784ca505242ec37505b50d2e42e840500fa2d9c1a58da91bca169458b8dc7085205a46f3938716ca01f46f28627167637aa58bc07d1af6101458b947d1bc12c5e03e8de5162e379c03e89330bde16941f087a90f4221ac41694cd251618b494284c11bc60a440288d931e03070c0574b1780fa33021a5cb6710ba101403e8055162e0ee4b6f834b17ce20bc3d188251d8e3c04a2794989e03) (q (ReplayFast.packedGroup 6 0x33ce24b80b92952341467980471a4603b4095832b2cae5592691c477092d3416338925e99e71a2c33c849499db012c18382288213041c08480a899bf337c85d855b2131298e3a48a6299cb0d1c5434cdf8aba15848474cd5a18642442b390b2999318042c54cb3864a4d12645c2791495320e02a941108a931f6146908c98e7133c8d94c6b87ce1124a3f4c65a2960ea40544c61808e4854043453f8a7e111a62fc04f0449316e02382250686595c9289666989f05cc0494c3588da043c0614c07851256aa601c03719712ffea36953a97e7107cb2847e9a2ee462c44280050fd2528a0a6c5f3000a001c0a694a297ab05243d785f3051a22ec04b80050002001c04f8143028a4ab4a514183806e0ee41168455108a210c3d18bd5029200dc0c183b905de0bd462594f9051a504c6034bd583be1e8c1dc82f517aa2fcc5fac7a3051a22ec04b800702ce4f8a5f9c3b918be0a342f988bb012e184c00395f297ab0ee40a4c7a31176001c0a44bcd856e452a5cec069082d2cce5998279250505463e5815096df011417782f5025e4d321dcc597077232f2598c6790d160bbc17a849501f1281622a884528361fac501c0052241213e022913087730ee40208037109e059c920484f85e20bbc1e7837a87730ee417982ef009608a21dcc3b9109e0c6c18785c704ea0bbc11149e3a85e4f72427c3b9109e281450189e2940b0c6c9cf8bbb16622ffc5028cb296631154421910125da2fb2567c2a10141287e144908c909f0ee46978597109d2816029958e940700f40218b9c909f010442789e399320bbc111824905122ea4ac58c94909f17fc33c831b06321a2c1778c991406192c2d89275109e52541118417056a177c4f1849b16de0bec5984a03851232b24f1c08d07d217fc18c85b1109e1904aa58d048faf023417982f507d256521dcc047264d060e0c183b888f317fc226947e83bb01f406440f7889610741ff405b8ab657d201bc05b058207743eb808d019200dc66483e701ee013c8cb40f783ba00dc3eb805b05820324664897f179a322c028806919da509c07b8c34806f53b43eb803700b60b040ee80c912fe3abc21e8c73051e025ca5e81671742312a01bc05b051e0c3c18e82ef05ea115442287a3012e504c8f0809502ce2e7401b8478910322043ff497f811a320a3ebcbed00b60a543eb494b908a210c3d1910122a51f5e02d82890fad235ea0484568faf016c160831b06320ad450f41dd8fae016c1608319061e0f740ee87a3108a31f417882ef11ae1c941be47d78e36252c17882ef06fa0ebc69b81dd0f521fdc02d87d7052e0b324a5c94b0c9a1f5c516494b8fae31f402d82c106320c3c17882ef07ba252c39287cd06fe059c04b87a1220225fc63589e318060a5499049e3929631f43eb805b05820c6418783dd05e20bbc392837f02ce025c3d1884510da25fc6a784cf0bfe023499f924519a925fe3eb80970f4621148f78c7c929731f40ee87a3108a252c4938d4c92971e8c42291ee91af115c493856d1a9907763eb805b0582025c0b381dc909f0c6c18c868b063a213a433c44b0c35213e2d893ef29f91f5e144805a8b2f013c99341dd86320c3c17882ef06f60e0c38d83dc82b3502422a4141852a51d202dcc9f00b631f40ac8bed03ba05020f7c845294a210a0a0c1ef02d6025c2cb81970f42440404f805106320c740a081cb008e236446b91968b2f07bc0cb816b12962eea0eec1d9051a04745e641d980720764a76845303ba49f20f7cc5b023a219c0b387d70f421e8c88088451776014c4a59377032a165c49381ee8faf059c499927d030a2e722cbc2f105ea5b520accc7d00b6327c0ac8bed023a05ac0cb894b0b2e0c6418e814103960bc417789e3140a0644b408a03075e0f4413c8bd50ada1f5a2cbcbed0b2e05ac04987a122021f246218d2282b3327c63e805b109e25fc0ac8c5b12661e8c422819505e20bd40b284db159e2fccaad8bf4959f06746958d4082b3213c0ac8c5b10cf0c6418e82f105ea0574a008ba082b324cc3d18845018a0c6c18c82f105ea064c0ac8165086e136c43382bf159e196c5c78456959f47d41bb82de90cf193ca41871b171e15f45674159811e05d449987a70fb61e8c42287a12202056443385ff267e348c98a8cbc90cf219c17882ef17e615a48f781f118060ebc38d837c92ff327c02d8c7d109e0bc417a8c5b09aa05940ca928712661e848808bed10cf028c1508d36909f0bc442788671e66316a433c7cd180d213e691892702f221143d180930b2f00dc99341ef85e20bd462f89dd1a810476131954680b731f464f805b07ce023417982f5023a01a46f24153889610741fd411d80fa2eec1f3808d023a01348cb805101ef013417782f5007251640a980f701f204640b3931a82a7123c691411d99be3bfca138c2880b7327c02d8cbd00fa2eec2cb8c2880b7054c64f8cbd05e2213c79981ef09c601f402d8bc519ca219c630405b80fa138c0b48c65089a0f7c2678f4700b6313c0b5927d12fe1e8c238884508b211342ac856d0a2a1c64679405b89c6016c08e87a3104a4c8cb1c4f479e8e4a1e32785ff12a131966768bcd18ca219e0b593990239213e65e8a491a4507be04682f305ea0fa4034884e82a7327c0f78319063a14840e7808d05e60bd462d90f702a63d1cb4f83e900d2) (ReplayFast.packedGroup 6 0x3f2484f83cf07a61584144901686830c1c1a043c3951a293c50587550d1e1b8c1ae94e12b910d0678c816f1ef104f603d86a70d720d14177814b03d60f4c1e18139027a0d0412f8b0282bb03247f3407b868a2b247bb83c103f608147b7837306ce0dd403f807b243a132c0ae90af0a560d027bbc34527e93dbe1a283d327e9354626a84d1018528361a28a0d040a4fd2506c37306ea1464aa98047141a283e12b84ca941b0dcc1ba836705de42bc50681fb078243fc1e996e70a575acc2954a0d86e60dd46a8851881d30bbc1a2837506ce0dcc07490af141a283c9fa4d51868a03b409c4c63808e485c0424a0f970a08140fd83c121fe0f4c0b08b0b0a55283607490af06ea2e141b9836726d608140fd83c107a6058458583410a571ae435f852b18c635445078a0c9e970c9c8ac4f2d9e963e6a529cf2d1d7d13d67bb81731edd13c627a84f094a305cc0b78f1c941f283c528814313ea1d544ff4a5194a61d545264a0f94121d545074a0d93fa29440a18a0c888b10ec222862295ef10d421f862281d32bdc07484caa1eb112c2014b0b8a662c2c2a940e9868a03a4023813a81b705eca50936301b52bde12b834515930c1c09d4ac7808255341448af6846b10ec21a8234955b0f9c904435d87220d72555c52d073243d2554caa9155a2b22554cac7155217245554ac78b9a173c563440f881e5b6ab14c9f10d2627f294bc44b252d58664ff8a010e9227f2128c33d045e0942364c2c30d9157d62af855b1f1129ee2e385c115bd28465608abf0b9e2a9a503d45b1f71232610d868c89eb059c27a88c88a6710dc2a9452b8a6614ac5088529140d14ae295852d14f557ce05482b499ab337c66a55dd95822b0c3a48ac4abb301b4b4546c9845e1b226d3c34b1b4d56de51d8279949a09e4515550d88725432299ca8714f214cc504477b8d721aec3bd53d3a53e16fa857c6bb07420d025c0c41f02792b2e1cf80ac955b2b2c2e58aac95e742bc0ae4a35946a2bcc5c044f589ee13d453a4a7780ce0a9c05744f1919227d427889f0919327fc53b84f3150908e620684b481bb03a406e4235847208d23afc6e307261d7c464828b27a52126424955aa5271e9436c87a1220200e494955af82f6490aad2c455284652caacec4bd0ab6551aacdc63b056d56563038446a7fb17e49fe5591ad121a529bbc05928dd440e881937681f7016407d558f813e44044218926ab13004c9f3410980ba02ac041808518ca0424ad755658092108c200554b9046209c880882d108e44d4a59852b08a553be9a594ee846b08d401a46f18de21cf26d8c44d099e1c646d8851b08e2059cb01554987be3022aa3c47b298d548e32b9522857b08dc15e5133811a44caa9ec5770e321462a10c5692842249aa9dc455285e44d2a91c61f26a61c5638a861c88570fa41f3842aa9fb1a1c34084e096ff1a1c33a849495e3041c577c545039d28d651a8aef0b922bc251ac5cf0b9a2dfa25bc389071628d2208c775006a104408a84b69887310c49354f98e1e185c38f95dca9cf06d40dd9656a5a700e4969851ea9b7191432082430b81534602680f6a99b05ac8a087a12a2d43f69a790fd2a0931ae9018c6aa98311049a551738166010c0b791732a8552c615980aea94f11a42338162a94b313c0b9952aa8f708bc161824ea5d708dc975547985de0d0c1955477a6ee50bc436521588924852a36c049083e018c043474f8ea21d3a125c03f0495091e12c8246a8b7075cb2248b78ad222da891cfd122450ede1c483b6a8af0f849a047e181721f82a27c04f2cc94e5626b9394a87f25fca58543b8cb654ba9d1c1bb2d814b9e02f964aa563044c973410f821e4e8a689c3b91a2514260c895908a0714242814c7b831631ea4b8d37b12e117462e385d081af00ec06b4be7acca552241bc28b256120ce2fc883717cd1b065f385a50d8220caa15c6f1088d509631b854e82e302cc0b894d08fe71fcc16553eb81721f846794855a7d621543d09478a82b06b4463541180b21ccc07dc6450c820a442d080faa81302aca498a3ea80b018ca02540187c253329acc0012abd460e02e918326b146de20f806304d646dc959d2b32aad4fe603191069887211462188429993086c2db8cc8a7df196ca1f47b988aa1ee49b44735883a1cd29e8c1690191214601c8850a79f268415a53bd8d0e19d424c53bba40a4a5a9d2c06b017a1054089916ea5cf150c9735399a66203c29c8d1a929654e162d296baa69b4c5478753459e6e3f8c0d08e48a64718ec1d5873ea6430ea40ea531d873a0ea4107531b851a410a975c3a924752d1e3a58b448e9f1d243a78b46a5733f7c801847b1da54ad618e868b09652b961c78ae4a55b439c2a35293a7ae4da2943c63d048616121b1c4df06c546be01f931d235e092a3ecc1750fb224ca6a6cd4d2bf94a0e147829528ad49d62328414a4bf136c047951aa1f743ec1434c438f9644046215241a86e5232906c04107be13049065215891e5672906c8070f42313a8d9c78b03863644033963b0159462e0e18552a26345343bf508d8aea4a4a46fc8df100d3d1e9068c6a9dff1c6ca734817851e56ac3d487a7111644e495a8431102d37960b9927c9b631134a124d4f80ba02ba2c3c23f0b0e17026a6c191017236c47994d4180fa046a691c6a527a1223e35a8583111d)))) (q (q (ReplayFast.packedGroup 6 0x2bdc438c7110e4247da18fc31f062209d22a4c5492a6d1f56119862910e1069e1c891c3034e1f544094d1b845e0b1c1274ccf86ca0dfa656c4cf277d326e26d815e992b156c25e951e97bb208ca608bdc9923194c138925300bd22362f7828d054222f40028001224e4f923dac28f2786221444691010f5644a4000953884a34bb43da886b0bf20a84128862c98971e747d94c4788aa21143d18c06983704bc9654c158ab65572607d4ed2941300e0318421010d2fa62ff864f29dd2f8e05c8bf497c31b8c1ae415182a21eba5eec823104e532442394ba97a302dcb2b4489817612225e4c4a9083512260258191060e122407c4acd97922b343a98ac097931d443ad8ac4978b11049b893b4977715c46d84bb598ca073a2ddc06d0b76105a5d8d6492a992eb6354846709311eb602994dd0f5a44a2082c1050271036e08c80da9753108c7584503891a140a501c289140655325d1c7110d192b462168a66817b02f48dc42e1855e091c329826524f202b41708017004a2b424e7d14b00ca0b744e7912e972f0b9c1c68b33a2261eea3aec75d29012bd60ed8b58869b0d343694adb874248aa3e0c3a92c9d1eee34d90ea824f1a941a941258202049a08ac11529c90346080845d01a212943e0812484bf1a948b8406188ca1eea02fc25f00c2017cb57425f8106021412f90fe94370f6c846496d8a161252420c5ef108122d69a587a091130ee467c487d835a489a432c5f30b4218b2178c2f105ea136ca94467f96de327a18cc6d908e25a52021c0430512219418c860b18290c6602183190cb20a34689431990ca193c33f831890cb344c14680428633010c08e82f10c16193c2cb83b9176a346c685886519b210bc18c4251807a4bb43d787b1104a1b6412883f28633346c18d8319173a2fa415f82a1146d21962fc84050b4a10a4599483380d2238a3f9c3b919b11f9e1f088328087010c67c468b80a60a84a4240438306010a344c4e7280119e656d8af50e9a1d5c3ac8b7a84a3172ca6e414d8d1e09443a487e7116a570a038c29b281d010e67c8689049205341dc860b0cc61984b6885dd04d6010c0388b9d177619e49688c1a8cf30ee42f980370316286c37e83bd8c2625b44464071877200dc33c868b05de0bd43f9887d10ca3ac448b804f07fe466402884990be60ef40788a1b02321bf430988890db200e403848659922333c5f0829b00a6503a3f9cbd117522e5c14d88650fe521f601e957300a2105c5f14043829a1a241dc860b0cc209ac43e8ebb0086506a43ec0c50d1205341dc860b0cc2177433c868b1d623732344c6892d9e33e2432d40b077116762c1887d10ca1672344ccf9029a00dc1dc860b0cc653c4614803703161a22427c2ef05ea213a50dc2f105de0f4c1bf4689a89e012c598468592321d44488414d8d0a2fb40a68689052a2e8c50d8cd900b2300ca074a1b829a1a14344831b06320b0415a8a1a97470a541dc82818be64a0c0028001224e0a0250dc295008e25246eb4689829a1a1475c868907723dbc6858e9d228d1a260a686851d721a246858e9d228e2ed2344ceb90d0a0534187831b058209d4a0e8b970d12286a0a6c14d17463cd464d4ba39896344c2cb818302d232e20a6cc4b1a261a1475c814d16df060c67c414d99362f746568037107232445d18c9508aa506c4228843007e1fac8808c0f226a2dbc0a68c4697470124031841f2332498250dd115110a223488087ab26b254e2344c31b06320c3c18e8bc90b2a513c5d646859436312c7c78a1b1a5e3cd401b8eb90d121a1418d83190caa0abca0b922729161b540d685c10c9217b4a0e8bb1178a2e8c1f0964d08a934be50d8c4b1a26326c0b485971971312e305864f182b0ee464d4a1b9d72286c30583b91a1630547b78039189601a466c9219198b1e6c3d1954c98974e848a34c158c160ee402e897f19720104aa687a90fee300c9d082ca98070bcc1778249008e088250dc2c11d7234bc0648a1b00ba25fc60194ad23ca4d6c8a58c4b032a33141489273029230543fa92bf19fd2876a0f911494370c3c18d82c104ea0324b32804f1d75286650e8a1b0b9228627c7c07d1f1d3e6e0ee897f19713e3e0ee897f19213dbe1dc8bb49d733ae47b74f77807258827b7ccf9283a2eea79ad41d17513aee5d6941d19713ae6023826b2cc93a7614a8be89607458400b841d08720ffa564c03d00a61154a4287b92aea210c117833b220251ec04f87df151b0e5407f880490a3014c04a885125264caa527ca83150a1d245434a279b7e05ec6bb4a0f9f1e57d47c64a0d851a5b2cadc8f34941754344a842d5873a0b541ee49ef8e9228ca353c3a10da914ae379912c80f701ecaa9807b01da1ab4506834505de0f0c09c83c121fe13c633e84988787011c50741fb83f63b940ba8f9a83f705e40bd8eba827b4e2474e40e985123b6a06dc03f01b501ee1ba837303f613c409e820500f603a41e1830713de05e40bd8eb9051e3b22278ca3113ca13dc51343c3840a28341e8858086830e7c1ce8d4e83f704f4102807b06e628940fd852b13ed07ee03d813d144a08141b9837514e227bc30783c2827b01ec512837306ea13c409e807b141a03a41b9837514ce27bc538834103f614ae14683c3941a03a47e48175060e3c621a0c37306ce0f0c30783412b9a1bb478c90d102ea) (ReplayFast.packedGroup 6 0x272621f94df139134fe2e58940936f1aec37491f68f770cbc3dd45cd8b9a24142e48910927f21d41a482d50c911736adf85c70066007c49f85cb0b9a26dc69ec89d044d24fe2e3801f004e24fc2e4893d26d6250a620c2891fb5263e3a4891092bf263c4c88749132525564af8954938b27144a24a138066007c11249c987d20fb42de83e7196e331c66985a5137525ee4bd89be938b24ec3ab894292f726f43ab89768a13271c4e2875712f50f5e4e4874d138d0b4e0ce937280f70a24988402d80f63f0c03d9099006e10fc21e8435005a0b4c92980411492310469f83d70a1211c42ac8a12988342649298a4921750b4e1f3904721322924020807b006e10f421a83ed07d65274922847102ce05d478e8c4105a50b461a482d087af10f421a83ed07d642ec69f8d3d0e260f5a988d31122094dae8a780810855447e01c911e90c3428c43090a6a34b1af419183270d764692969d34b10852a3654687df049d234e46992d30b964d52169c7130a3901ee92982d300f640341f3801f004e0fa4556826319010b4e16985c700f6046c80648e98d5a126a169c07b201a00cc00f8027229623a4169822491d301ecb35900c80f701ec0e8c3e707d2109c47a407ba1324d8c47a8033003e4dac03f807b114e244203dc8f526c6494c9b5807f11b604b42e38c9905920744478807b11d14dae00f80272b4624329b1c8f507d20f9c21253398066007c013803111f94cae00f80272b59494e1f39046a37f023426c9594905f516c4174d9b862a46fa1d3c0631b350bd615080a2840310dc9304061825e04b4024802305ea15cc10081fd0aea4984042932b086e10e4225840108d24ef424c80c30dda0e9c1d1855700c209ac877910d24a50bd69308023025e012421b844905ea06ec8fd8551021e105c0428401277a09ac87742f5a3ba0bd4011812d0092595c042532b85ea008c096813500920214879932b24c210dc2ab9577021d4cae09682f50092008c04286bb2cad4c860c09212a61306040d886eca5971454077851aa57f03d4b6180f09af7012c183818b1af54af601e962ca527563489551a18356518a3b6cb2d23423b921a6c76d06994286850902ea5073fa414a8e68a28b1cec3224071851e01c414d80012289494e8c886670c89440e8818932915b107495e487586920b5c407466d8c1e1a5c2e795c5116622b443b88750b3219b4ae3524f9c7a3efc0ac8faca43f0a2476a51fd86220c4c1878317062a4c224afc9610eae257a044c267008e022488b918b868a0882875c4db2315346e146921f11752b868048e8b00fa37ca3e1c39f073a02b2168c39d05a20f72198c331019a1a6c3e1489f82022b8234fc1132911184e19a858304621a7c87587f90ffe21ec43b87e5113e16641278d1b0bde0b2492793390c25204e267851a8fa353b404b417da58205f43e88812a3874dec20d4b2b82de2caa8dcc143034d46669c780aea2e33eb42b59098a2c31af4121832aa26319041218644a15f112c30f4b118be61ea43d087ef2b12201a586c5870b820fb401a46698bfe192c320459f8cae1c2c30d4281851e0a54140459b8b3619a42cf4171852a05c2487cb0d162121a6487955a9093156c25e82af109214e40ca80af00a2102ca11955a909321a442450178e360c1cab34eb9a64208325bdc1b904152a76238801d860e007467648ef8e221c84ae7848b119233b20eacb7316ea1d5c5a1416f96f605bc0ea8d94913715dc47746478cae58720eac1d52d251466346836106fd07560ba816f1e623ae40b38b2d153a00fc0ea86fd1ee213461468dcc83ab059c0b781751e622cb475c82c10cfe42bc03e83cf202e15dc9e4820d22623134268843703aa56c41e190fe83ab083403e932103aa191c1d283ad06fe052c3bf44d18a3224dc28d81d509a20e9444d837ea26315dc1068519279201f4224848d126e4c840ea8647075a44c280bc16702de05d47988b2d1d7242bc54e803f202d45665428a830eae296a80bcf711e9222ec22487a3126e211480b8456a15f42bc54ec44d0e4a58f461d83cf2c1a0eec1c294fb0cb64bc40a58f751eda2a747b950af845a3dc275dc03f2ded3ae675c8ebb02de00fc857512788924c02889c6370efd42beb108f70a02f3dd42b08f6c9f1f4814a874f6f8f3a54e275dc167165a00fc75d8eb89e6b192ca414ebb851202543d188450e4a11345c294bb0a353ae60b78f3c9d5b224492c4b7b96f65a4a209c6bf0d7a104a5bdcb2d16f605d40b78f31007e059c7568eb9154a3dc275cd41b1d720a2479e4eb9889258f47b68725079e4fbc1dd91fd1eea3dccae5889d15393ab60b78b7b007e3ac420e8f5900aa0f8422a92d1108a211c12486d900e6031c02793d49b9b17cc8ce43fb88920fec2468441247216bc2c58025082d2dee0ba816f1e62059c5bd8f492c7a1c942268dcd1d3b2e1428d4dcd8aee3db47ba84511c0a21125bdcb7b02de00fc7b896211e792dee0b78b7a96fb560404f4b7b96f63d240b48f7096f71c9422a88451c0a3d225a4cb7b16fa1d5c5a44db1809e47643cc950f1a9b48e4243920329192cb60b7817b1ed52cae78481731d592ca638d86570c392c3e18a831103a52c365948b0f0e922c32594c7510e9a2ca2588cb2d16221d5c5954a0b8e4a282a697c04d0892123c6a64c73899e15c4639851495ef)) (q (ReplayFast.packedGroup 6 0x1522069c6fd01a50bbe1778c5a867f590439b4337807e183219ac03f2dc50cc60338b1a86170c54b8042fd8c164f42173c44d27dd0a6601d95fe8023075c00841ff87c2446a0fec11d24dd03f648a80d3921a034c47a83e929fe284a069c8f5121a033406983e7003e009c1f480fd10ea246a0edc1a11e6106a6429880081fb03f448c40d381a606a2066c0cd11e106a606688f1005a24443aa80fd0066007c013803111fa00b43aa81db02ce075c21e803103fe08140af88d9123223440fe81a911d907f607f83a1121a0ba4371839106ba46e44088521067e5a5c5ae863b120e08cc47241dba672080c46a41a98742464a07ec0d3122a263c01640d3a662034c019801f131a177c11340d38066007c45340cd805a0334394874d12ee0f5c5c18990819b245401687591286034c06689ab134a4c8c339835103b5033606980cd128603f40d48b831362264c25893230ce61b6c37a835306a224f44c18989123a26144b5898b066a08c434c81010d6e11741748389223106a601683ed07d20f5c4ca89b5096243c434c898d133226ec2ef86b708ba34fc2c1933112ca0b9c3dd87f90ffe1e5c43b86ff0b31034e0668943005a06a40fe80fd0532034c1eb8b831325034e25889c92a02034c36d82fd08562e0c2eb95d285fb189c4c6893d130626244c2896b0c6e1a6422e82e9111e262a14cc5df1326034c3398351131907f601687590531076e0fe81da8353250c016875903520a664d295bf03b600b44d281fd8bb2261a0edc033003e34f207ec3e707d61a9407e8921092906a60d48943005a0f5c4ae892d0962266435b8103131a177c4a09331066a08bc5cb89648353250c0a1cb8311e903f61f383eb0a1a248a066c02d0eae0ebc00f803102ce033406283370a1221c44bb81a901e2247c9ae80f3061607944b78389028624c41d6854516ba03f20a1c3e707d6050c0be84e3092906a60b3802d066e21c44bb89d5075e1424062875707d207f449881db069e0e340768c2712ce0cc44cd82e7065e0bf44b786b702061fe43fd86f50e8220143e9881b264614840d483b3053225521a7c1db018a059c00f803101f2265c18584f712de0e240a1817c866f059c00f8031066e049c99880f8866f059c00f8031273103f64bd80fd0d6a059c016887112ee27541d78509018a1d5c1f683eb09c612444e5896f05d20e2419880ed123e0cdc0f2817d028624c44a392b10c76266c4aa810104664602198c0c502ce007c018896701e20cbc17e87f9101a2f8449881fd875a07f457840fd8d6a00b44bb8871075e14243ab83e707d612548af86ad23224c8c4b3899b12aa0b9c19782fd071608cc3fc8805020624c4069c3ad2ba10336066851b086a00b43ab8cbd01fa034c4b340fd82ce00b4438897713aa0ebc284875707da0f9c1f583e905ce0cbc17e87f906621734613899b09361adc339932312aa0e2c57789c523360d3c4bd80fd04662012198c02d0eae21c44bb83e707d6079424d919113360404198443582ce00b4438897713aa1aec1d7850900861d5c21f843d086a0fa428e899709ee3bd43e28af71e3208b476a807b1382387a28dc0cd2662059c4e38cbd0a361e4c215d32b08551e4e0168759130e258c4c18993229e0cbc17e84b1123a20044c281e50f26227a28dc0cd02ce271c65e851b09ee26542ec89828a37059c4e38f08819b0334998894281a7059c21e843507ce0fac47440cd82ce00b43ab83af087a10d41f683e707d60fa4069851b0a3a271c284897712ce2754173832f019a1734613899b09361adc339932312aa0e2c57789c523360d3c4bd8233166603f607e8103027207f44984aef87161adc19782e7045e0b1c3dd87f90ff6201440d80fd02060ecc49881d7075a2bba069c02d0066007c0698cbd23ee229eadf88a681a71d5c1f3896701a6125c4cb51f7932a034c4b24cbd87ce125a4e3c43d086a0f9c1f5851d0d4a126a4d2c9c70eb22692185c3ed07d60c2c4e549d5887a00c40b189c902bd25de4bb87570ea22752474c8e90a3932e635d86e9008647da5c1c3e707d217642124943928600b2258c3eb07d212c24e0c0270152452c31d950092471a9424a4921805a10f421a83e7003e0fac01889230a3a1d5c490812726621a944e0419b873a066a4e8c39d056910fe21f83e720860a3447049c98a8a1d024e0c0f1093526f61f3801f004e0fa44d9cc81241126c61f683e90c722e0a4d5c9ab13aa1d4c4d649ab8eb21d344d8487190e227343ad89ac92db1aa44b6497793a21d344e6443f887e284a4a3c02d10e21d5c3a6950113a1251694182a1052e392221fc43f121a177447a49438eae244249dc3b91971246e040842690e31d5c3ac89aa8b9b247c3ab891a887f10fc1f39040887f171c21f85cd10e20fb4019801f07d226f411d822490e324344a18043087e171c4a285cf12761aec438493b805a251c3a8893b12bf00cc00f83750451251e1f683e9138208ec4a3493b87da0fa44bb823b1275251602189b30d7a21c24a1c3e90b8e0fb421f890d0b9a250c4a285bd0c6e00b41f3842512bd25164de85cf1365250e2e6890d087e171c016890707da0fa42de83ed07d208ec31b8943128a1d244a345cd8b8e0fb41f485cd0b820c4c28845cd887e241a258c541096110fe2e385cd13920f9c21f8cbd10e110fe21f84350c41) (q (ReplayFast.packedGroup 6 0x1da428c832a8d130a247dc85ef1ede1a24a9c47bba8de0004b7b4689a33a1a243d047b38d920a7c6d58f8b068a1e5e144941b08aa00044228843105a102c3cb85a51f811e5e3f587a314063f521a2d3611f7d041600f8049084609ac3a596092aae445c010951301da0d14082407983be02349f8968309761bf4a87850300f11de6399857a8e97108c883472f803e188c375852c8d931b247b38f9885271fac0ef968302924fc49f294a309de05f6149817c8e5305245f18f308d930a7c39786c90ef23e82364c6c91f310da626d836919351b26a22872f0d9201f4394864f11ce1bfc71f93151c251cde45b8fcc8e531cbc3648d4100fa239c020949d0e6e50ec9bb8e471c7e555470946c980820a7c3a5864f0bfe25446d693151aea1ca46af86c9248a059c5b447298c9e17fc4a88dad262a35d40208f2f055e16843228729109236bc6299569191e3cc42298387189d1cbe3978f988f2b0c1c9194793904e211c22847799b661d9e0ee809c8ea720941ae474b853e15246da8d5f26ee046a39bcfcb08f63b2a397c0410e1b5bdc7c542dd84c601f432c960705ba0f0c88746ff8bfe53ba37ac5810aa11b8e2c386488db7182c92746d5a7e253aa1adc35b08a91b265ee954b1b5d1b1614d94848d874c3c42146a1a5de50bcaad469ba282210a349c5ff0c9a5042342c1411c8918a69bb8f908bef0a7c6d545db8e3a31ca2cfc6bd2d890a7e3e7859f0bee01bca3e85f70bb6184c7d3805500de17dc2cf868528de0a7c314468597963f4a14fcfd72b5e112c14f46299f8e51bc7e54625a706155a309d38d1f7d167e2fb85db0b3e4e34628459f8bb6167c28787cf0b8e0b046468c891c8600e404f84548b3f176c2cf8fc08c1b2ffc119958b0f720cec54645f79f3217dc306460fa7564662306c8bf0bb517de01c85db05823e9c30584a28bbf4bdc5f5865904ca0abc42e44a3ac2a527422a8c8317fe562c2c1869d108e08c436c84a3067653d2091c03d0245176e7c585d980725bda2ebc6e10d2e160c95444818bee12022ccd615293a1a742d4429fa4b63b2a091c45518b21154ac59615293a2ffc42188470d3a11ec2c1882d0db21664a4f94f510f2040419d812281fb1154b0a949d17fe210c423869d0b0620b436c8599293e53d4439810101f90a762ff808d245d027e0298843108e440436c80a1013e53749b4829f053a03fc92545d386a210b22e6c21b0451167e1a58fa68a9301f46d38db48a5b0894111821b0d5a1a32295c01f0172013401a451b82fe5732176c2eb05da1e1a286cdc900fa397a284c1a102e64dca27cc601267e2dfa236c46b08da4e049e944f78982474225cd289108512c62bd8a80892b483c27c447f8e9a1d4454c443f80b21ecc001937485ff1134392845e848b48fc8f741a98d420bfc0d4847e847f007c11f8245006910f600f922b28561b5215dc2bb08a90fb60b592f9226d0fae8e58c711e610fa6889878487cf0a44a3a43b580d2522c148886508350e5e58f8b1d0b962b4a19ec3d30f090b4e22a92d728350b1e0bc82d28577508c2054253807a1ee20e8d55b2a92210a0a1c2370c85034e86b907b0b4a4372066c6930d9100ce7df811f1e1d00c634d87bb0f2a1c1a016c5f92419009e162918721d9007e4868143003e009c47a401f83a2007a013c90d07ce0fa4212842700de17742e38027122223e401688db0d2600c424a82c704a500c6066890d008626dc35582bb0e520f9c1f484250ba617742e380270dfa254c4ac89570c2624e2016c02700621a140164031819a007c3b7890c804f0cf4478401f803e010c486401f806600c400f802711fa0e5c1da802d019a10f41f683eb0e1a26dc8ed891901a634a21dac33d11e203343a9890d197224621cbc33d11e2033438b86a3005a1d6c488433d92be03320e8c0cd07ce0fac4b640fda2ea20ea069c0d3072d033607e890d019a007c01381d1010a0ed42ec891081fb033400f802703a2021448683e707d210942e385d3087e03f43a389150d1e570c45987e5067a074403789050d86241a24dcffd1fd6169480040d38a4214a406988fa887f033446d43b5819a26f21cbc52d11b10e4e35c86bb0ef90d4e14b82a11c990336066890c857b0c54192827481a70fac1f48113097103369b180cd122a0af4069876712310af6066891501a619443a383530736171c1f683e92336126c36e8393057a241c48288e50faa18a443f8396872724540698657093610fa1a9c0cd0692176c2e383ed07d2466c02180fd0e8e1de43b3891906a626fc4e689b912e626b431288ab10f647143ea88dd076a2584294893525d626721a9c5c70bb603341a480fd0ef21d9c48c87470dba0fb41f4919b008600cc00f80270062241c488890511da23f41c98625115621ec8e287d50e5e0d4c472852911b24bac47d443f804e452c63292070ca2032421f40cd8bb6171c1f683e9233603343a38915120e244448288f111c21a3c19c860f0b06597c362449b893612c413881d089632ab4131849b87ce007c01383e9122a034c486865d136512561f683e9045e08c447290f1120d0c7622087fc86170c7418544358756566a215c6030b3d0fce0c7889a87af195450d43b38ae232b21c8c6bb0a550d7602083f286a71d2c555435188964b8a123c2b1048d01b6036959e869b1a8c1a6434f88d6) (ReplayFast.packedGroup 6 0x2e2412b83411a9224ac054434184ae01745c493152dd63b7465a892b1a9e481cb1d8341184521ce1dc897b130639847248455108a1e8ca508e17025e0a243e8817310e5260eb7c8cc3192652b41448c4d02e61f424bdc97b1e1632624bdd6f9295a115464c88450f4625eca4d8289195125ee1448c4892ef4c6caf44973928e3f7c4b7cc472079251e524804119324914a4e816702ea11c400e921e91533b346038ee48e731134b0b449189224ed2244c489160a0d8cb2a449f899e1124047849f1e8e54d22fec08d0892013c30845f189aa0624a46860524063534060846f278a057a293c08d099e070c0c491df22de030463544fb8bfe58c2175c08f09aa04aa06ac7cb10be50642f880d482db1ce445440d582da13ec260961301a90ba617582e8898b13142fe45238a46114c4219101105a44d429894b28a47149c291894692db0b0425141fd8c9e17fca6f81fc92d74764027950f2d0e50d24b3c08d0c2125962ad96aa868b4474012834492c7108cb7e4961890e573a4afc29f28f90f9e13183e72e0d25762d28a191512173c5484959899e490243cc01b2a15180e301887892af1804b4349558bf256ea11fc23f161912fe25f85fc92a7155c2208648928f4e4489a462b88aa210c416884b10d616942f7946f26ae18ac2978cd6928710947668db904fe39224a0c7250896196c1e8925714160e4ca1b462188961c642bb91f50ef650e4310493d9bea24e603e8e8c926b4554a1849318aee1b32496c1792841248e326952e9243156c462491fa02a29247f4415182a244d2486c449121924762bc8a80923743fc7514919851a56aa274c4e908a5241e3298906922b0b04488c06f15c1243626a83f28bd344049eb42718ca60b0433f8271009217a46484907855e167c992490582de547247dd68f08a621143d19453200523e62ad955d1da51c2e385877c80bf017402f48f58f461fac501405f98ca017a478c6ad0931239642f92a091af0d5ca5146e1a56e47e2161c03925a21154a0d88430586534a1ddc7250775184661788e50859133630886e108c21332429c8531d2520de2be8a6689cf18d409541e9851601642f9883711ae4bbc27381e891db031c00a483d907a3b72474c6c51c1523968ec87991a9a100a470c4cf23b63d1a0aec15d1cad237642191ee8b1b1a5c2c6870891b715a4075469b8d36556a464cecd26c23b6242ec5ff10ba188c09583790e42135c464822891b34ae4a4e48d5a42e3202468d2fd1c3922ce0a09008915717fc327934a914f5adca6748a38282370a44fc4370e7606ec2ab489b9ac203246dc488faada343a443cd472ab521fe0ac8dbe90f31364095487388ee38aa438c65528e52196969892690bb1364303812a90a70324826484989b642aa41dcc951bdd204601e8c448d3300f4ac582310b3113f6232852c88bb0864b1d40d588ba13f434c80d480f301e422a480d81923a2a07ec03d01f9183694985ef08aa212c43586b3007a1e4430648059cbe4d847444115822a155a400c84510861fac88094a3226a0d5c45144078d6a1adc20342e985d20a123ffc73328221104963855309420654a4f91a922691ca614b93e68bfb17f4405460d80b2115442194852202183489a46c98036500a309d3dd1bfd17de1688acb07b91526896812a89bf059c07940eb81d63e9a14fc04904c61fe2075c29f01d61b241f080370bee01f43ff938d1002137c22491d90a921154a9d95a5108a1e8c146814927e21ca43e894131e6214c46058ec502ce4f8c060849e8a931b24075829f0bee01f430987fe89bf0f847df8455108a077c2a484de90030f847218455051a2114a0d87d1029200fc0b38f31109a384a3ffcfbd1c7a4ddc7e047f98892573c24394370c461c3c2964549851a4fc48bb84ef0fa1137e3d1828d0e52504c761429f81d60a7c36485f708464d8403e8eb12a82555c21c84711f7e59e471e8fb91d82016c01f817b051a17cc7dd87f9117a0a448e68fc2868b09c40248224853f1b2426f80eb053e15241a28e3d111a3f023fec28d110d1fe62b3951c89bf03ac14f85491abe36d426f86db911a36ca26fc50f01d73e2c26f80eb0d921b6c144941b0ff2050472147f9807e115476085ff1086440401b935908962f6c3ddc8ef0c45179e35e86b90bcd18a634484e089bf3e2c07586c90c52137a03cc079108918a6144941b007e18a226fc28909be506c01f927b1d81137e144941b000200fc7608fbf006e112c3ea85ff2b9e119c24984550fa2210c416840b0b425a1c7dc81731e62137c63f868c8d0b12ec588462985120f8422a96f70fa22114082c005052503ae364829f01d618a43fe86850f7636ac0828fbc8d0b1fe4314c6290d0a1eec6d58fbf26c23ef23fece37111a3e523fcc2811c8918a66d18f931c6e3e549b08628803f007c8df47e5803e4b0a120c01f0481045600f811481bb007c06e47d5803e44ca208c01f08211ece00f936e8a7f007c29f42ef803e0bba23cc01f08f11e5e00f8eae8eef007c63b46eb803e465a344c01f0dd518ce00f947e8a33007c319449f803e4492223c01f093d04ae00f8446806b007c01a40eb9f161e5c3d9829f0d9236ac02e860b011a00dc2118eb11f821a2401f8ec1003e108c024826b010e555c07388a101d6124c245812b01da086410d85c50bca179c33186b90eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db42fc921d2d2257e477348e5adee385246ec0412dee3b4a464cee92dd63b62459c0ef01960f84202946f08aa4ddc0288001108a210ca0d8825105a4d5c203852701d622cc70f8ee5185a510ca4e835d1e2a1a742c78480916751bc00085a50b8a2ec476645c588aa2114a378001293a13b4a2b452782f2487a077c0cb0c4e101427380ef03d654b478641eb80fa098c023865925ee2fac11283c327520dd410d82db0b8a0afc2f18311287607aa077c0cb080a03bc1f795cf26c211c429380eb2a5a139c4648f1708aa32544218f1f22024d6c8958e228a4f03bc06584e72a5a4d841f788c9188e3c5a077c0cb2a5a101407780eb248a0f847668ee50bf22404b488e1726b63b9a273d46f08aa000491f40efa9ee49147668c471dc9032e06588e701960ee407790cb1166032c1dc80ef00fa027429390430892098c20288dd01d623940b7808f09aa5894273970691cb0ee406580ef1e1d23761dc80cb01de149c0ba8f0e9167149c1dc80cb01de1014459897721b922ce20283b9019603bc29387c101d6098cb83829100fa11544219101221225bc71247c182f205d478c434180fa0d02293c52711ce032a293c0cb077203bca968f0e8683027482140ef80fa10141a0938d26c203bc3e0927b12be300461f83e70a4d1f061318223060e03bc0b382630682088cae786ad242e0f0c90e938d008e1014349849901d619f48fe80812e0e0f3c87f83a30f8257ec1c0820d08aa05bc37e8559108a3c6c4728eb481df0d049b0938d080a03bc69d895e81df098c1a0822326c2052c023938d080a4ebcae786ad08e2485c22588b3091603bcaf88aa901d643646ab93e1125922ce131834118be086c023938d080a4d849d782232b9e1ab490e807d093219f445980eb2a5a0f9c71348b38296075c8638aa903260db422a952d2996389c0ca81ee8a4f05d407543418682149c1318047080a0b74432cc81004a22c237fd04f02f63bb2349c17902ea3c6a293c5ff0c9e2544202864f03fa03ac0bc81750dfe01f413196331c3d0d061a0924520890d062ff864f12a20d049228059080a07f4075864f0bfe51dc29390490d264d2c46e90508a4f193c2ff88648683239c20281fd01d601f41a092451cc10d0652485691bb2385a065c3b901960d0480481410772032c1a090090a4e22ca4bbc17b02f205cc79480eb11523e02459c3b901960d0486545278772032c1a08527116517c67128c392df1149e202892b1d7649ecab091d90772389461c96f901d656e429385f0835327a40d489f08e970c1ca89874a91670ee40658341080a24ac4b788b3216e0ee40bc817301d604bc23b8e3518ce5be24b7c3b902ea05ec0758e931a8a5be2459c3b91e32389461c81791165252e1b1929d160922ceb7c80ea86830d044598141201522ce2ff80592b9e011cb1892d508aa210c8809135032a557c4598ca30f7522ce24c846708d222cc0b3815f165a3a940b98ed4916754b47694341868213ec4b091d91a7642b21a0c8b30682402a3ddd5cf0926122c9a9844b0f750d06225840508aa21143d18341100a393a459c8b3078657bc7464805adf219ec40248b38bfe112c20286230e22115442287a3068220144598947831633b4183812f27b122ce2ff8455108a217c3d1844b0c461bf4ae784711256251c45994a11d09251e22587b3165524ae14487d09167387c4b28e2090e72b3455d4805adf21f549ad867d295a13821a0c5ff0896188c37e95cf008e4b5423880eb125a24cc1a08e1f0d43126423387d48683349447740cb8d42410c35080cb06820ee47ef880500b209ac42482892abe1ebc3d1941310e5212622692e2901b0a544a54805900a3fa4649932f1c912016135844d0e4a58cc79a8ebb1dd91a8635088b3101a1a86a2280cb8196201482d904d1fce10144248e670d42414c480891f82f205ec0b980eb1dd651347a8484999960ee4b7c897701d520160658fdf07720d04065880504d62124827890102f621ceb198eec90930d0406583b9100a192c13592330c3a58cca2e83791a221db4480480584d610144028e69209e311c0758cff26b624ac60a9054900b09ac2e384050c9651244b780eb2df220122ccca4901d5032e020834104d6171c0238849044a084c0659101105a442428f82330b31032e64c924500b201041f088231086550c22984f329d600540659633243d21261a0826b080a2124b7590151cb2247c075931519fe3b72424c3b9080a251c4bd80ea86832124821884910e60d024c1c42504fd25ce01f954c92573bb460c96f91c2d21ce27d904490930d044249445116521261a094452dd605721a0c873080a2124075892b0681254e0bd890092570ee40a08fe91fc2303c766805901361154ad294750576210c25082910b42440489a819525ce04bc64984771af64d14b2b873b12a521ce4398340915304bc23b4873828221cc9228167008201641f0845528ea3264a4e884504ee11c400a801d01963b52439d24500820f8422a94751932527442184ed251d21261a08947109205047f0484980b251dc6218569124e563c0bc8845032a37643d188a9180e3cdc4248fe286830ee4023840512e603ac43983411cd2334c7f4805d08aa32045c4884b0492095c49587f71a9e0a4414482ca868301041a08e95262a115481a8e268683011c202805d1902) (ReplayFast.packedGroup 6 0x175c0258b3109e613322ebcd791eee3b32241c483057513d67f08f771b9513ce7bb8fde87cf0aec3058041019258847289315248a120470a42bb80f20aec0b383e7035213cc7f08dcb007233146d444f382ce0ee403c840502f205cc07584cd007213bc48f905326362482277d0171b521b6442389d308a513360258d63175e363c04681ad017211dcafd8129026209048cc41a983523f8475d8ee4835305ec0d485d91d990f9e15d816700820afc1f344818082059c03c8405149205cc0758b691056209c3cf88471b52556c6ca944d1bdd0f9e15d83e710a6029c26680fd80aa01041f08455293a58dc5ff8c831086362c34e86b50d32160c41680fd09021022266c0792dd6289a1f3ca4900f24c541748123033d0ba63c684f311990aee03c9245248637220d4c079181e35e20cfc2891aed032e14695e880f306a4065807904c6067c2118c628197032c0d4c8e700f1032e03c80cb080a06a415d828d0be60ba407582cf052222f401f8f0c85d30aec48a81751e190aee0d48059122a01e406583e1080a1154ad294750576211435b82910b46077c3f582cf01d605e40b59477051a17cc1749177099a4fc2167c2632e0d06a603c891502ce01f413180cb07c2115442287a3051a0524a098e11243a4f8a0cfc19f035224540cf80cb00f205a413181fb262638c4a9d41a987ce01e20cfc0cb00f205a403e83411c2d01e603c82cf0352067a167c2cf01960a3464c8fde835309ac3a5419f859e401c0d480cb2b4a128422a88452a7620e448a8167013601e40cf812f059e0f84183847701ea13d424784ee89eb065479b934502e649247f041a980f2067c09782cf01960f842028307031611dc07a89150352123c22a884509df077c8bb93f1029213bc79f41a9818a182c03784f51072250a0cfc2cf00f21014075819f035211544219101122a44d48b3913702f206542eb816707d6478c80745938af627d20d4c40501d6067c16780e500f206a40bc816b0b26175e6978f3c8b27327c02383eb195224c472841a980f20c1c20280eb033e0fbc062859309c6123c0c881a88b270b3c20280eb2d1e312c065419f8b26016416788b31fca54ec48a819f28ee06540cb816700463f8c64d8f368b270b3c065860b09ea20e4724805d033f0b3c06588391926039464f8079008e24540bc816b1fc2067c79b44f59fca032472a42d3860e062ca6c42cf859e171c06585f3051e0f84b10845505a61b542938001108a210c35a81df0fd620b488a968305d251842eb8408859f01e446e82cf03ae232406542cf91ba24b406580790502164c20280eb006e032c167927b008e3a446a184f5011a24c602e80b92db6252a2c9c0cb051e326420280eb02d600dc1678047198e412c7328f4f011a01740cf42cf8be60a3c1f08455143a506c16986d5108a212c42185830b26172c00280010d6a077c3f587f7105a0b3ca51968305d210241d886e708c21c22496c07901960a3caf488dd119303141f08455020a211203cc0cb00f20d0601f8aa480f33b4c48a8341019601e45d488c902f6258c472c2811d092326464834111ca01e606580790502032c496803f2c4124b622a80cb051e211442187a3105a0254000892c820b0a3c3d18105012924b67868e1d185630a494296f91e2101e60658281122a10140758175006e0d0449680cb051e011c1f08f0d1c3a30acb3480791e2124b620280eb02f205d4784466f8cde4b0248ac0cb09071154241884491cb258c70e48dd81de032a1a0c8b31fbe0d04464c159019522ce7b380ca8683032c305834111663b3401f930a91670d040658865ac4200fc77143418196182c02080c92c42393a077c28f0fa1032e43282632c660d044598865175203bc0658915216e3c3ca3294a09167219403e80ef019643149bb8e8a868303bc1a0886581de032c2939008907b435c0bd8f2483d738940bd8e9281df07ac131963301dd07ae43280ef03d649eca228fde83d703bc06583b9080a07ac9b0883d10ca22cc2d2946f08aa4ddc028884b10d617e431682910f76452c5ef483d83d64d8406584e70a4e401a0f5c0ef0f2a03bc20281eb107a21947f0817902e603ac4548f36916740440bc817301d622a47a1483d8082059c07782bf953a52720f5c0cb09ce49142938fe481df032c31383b9080a03bc459826300fa07ac464883d12be0f0c19182bf2a5a05d4b8380ea907b1014313883c91ab011c46a48c9880a032c31388b303d601f407783b9288a23244af8bd926ee30c2464ce1726ee3ba2459c0ef0196189c20288b326c22324a96817502de03ac49886651875232645993612b9e03bc0658627077221946089437267922ce07794451fbe2196065852785122812077c0cb0c4e0ee4023840501de059c293826303d64ebc43282232b9e1ab40a592170786126433e8467116605d40b780eb294e55b48fe96a49167098c4ae8f0c90cb101406586270a4e20f60f58263008e2192293c0ef0196101445993610a4e00fc0ba816f02f603ac464845526ee212c43594ad2cb63942293c8b326c23c34065946f0002506c90f840501de032ca3780012836149c0758455109621ac421805126ee189c1f088e52886596c41e48b381de22cc0bd803f2dee400a464d6f7202122ce07780cb11662324772921f19312326464826b07c210140bc80eb11ba)) (q (ReplayFast.packedGroup 6 0x10142b381a8828b210c880809100f2051413b82e925c608ba174c277013e01e4202925a84ef027c03c844b045f4bbc6e1419fa15610dc92d4145908a1e8c03c8145007e067c04941458122210c880807925de35da06ac03f11750246a758091045e027c3d1828d282649ec0a2409188aa08bc048809f00f20f8442287a305d203545cc8d691ae252841ad8d5b1aba06de047827681ab2114117809101aa023404f807905d903561748843105a21143d194a1045e024403c80d5036e59e43b28d870ffa36220dbc091079e1e8ca50822f0c160f8417e818b2416308c37781b7109a0d920dbc2ab036e0b7c106876f0cbd0bf603c83e11b0e360c1ad862b09ce35cc6c08167242503563d194a1011a101c1178091013e0fbc03c83e1080a03ac1a5856928d62f4c6c380012cf209dc204840b1c12367c2d180d485d321143d1822f00f210141748d6929420a342f981491ab656ac4438d5d01d651346b542e9811a0244422822f013e01e417482ed8f462f0414681492826365c13b8d7e85d30244422822f00f20f8420282ed05d203aa176d417244e06b46a593f085d321143d18919045f024404f8079080a08bc161cdf305274764160867f28fa25841328659275a4b3a117c09129d6027c03c83e1045e35bc6fe808d04fb1e8ca508d85179e05546ce827781720b0433f804f060e252ca4a96da82ab1f2c3d1817309825064627809704fa000c0aa422f813e01e42878cc0812353b404841a98896573c92d848b09262ef46fb8df50f3210ac34640a788921842048c091014e0a3404a9413000a05140d4840500f2027c075927b045e36fc0b985f31b2a221ca268dc0845f0f8422a8293108906a604f807902f205ac6ca8d2f1bd9051603c8d7c814f3ecc048c1a90772027c03c8405028a02446b78bcf1b86149c1448e0b2826361493d8dfd02e6365498f894b086e1e6492d4091828a06a41dc809f00f2101422580912826029c3dd925b17560d442938bd2814f027c99b8079080a35dc29385d31b0d024699b8091014e03140b7819f23b251f44b08c3b215a177490e96ad1731067eaa68a26828b0ee404f8079080a025c049803f028a029e053819f06a21eec5e98527175506a61dc809f00f21014075893304ee06a4117883102ce05e40b588471b2a114c43692130ab237e43668e0283531014075893300f20ee404f8277045e059c0bc816b1b2a484c0d480950002102417482c31b090ba60b58d9502f2059c17483511652572c2bf8a330d9a28ac2948df885d3112ca3e925b180906a66ca81a9033e0b0e6978dfc845f10140758933045e025a13bcb991ade1eec6ad422f8772027c03c8405028a06a622580a7033e58cc67692e30f7609640128323179905161448dc2814f112c92d819e813f53b40539563013d03f64768072818f11548f0927d007201541f088451086211c880882d05da1b648849135080e527c8e98073045e03fc1ca833b04f609dc405878708c205140638788813f53b40d4809f01fa410a04fc09f089a491c1dd80a701fa4104a389044835303f47ef9347014d03f605380fd10720b0c30681a8858703f40b480a705fa3ddc72740fd814e03f401c82c3094503f6053803912da03f215dc2492e0d0506a6f89ce81fb027ca2280a709c603245fd80fc814f13340a080a708aa278c0d4cc9900821154a4e963710861a74880882d2212147c119828d0b51029e0a0809b014e027403c88391145050603c80a7028201e49e541418082120c1f340a7a88a027e15d8481013e40f40a0809b014e02746539013194a20e45648c98814f182c05380fc8247092490e409f8902490c0b3809f0d8e36a204fc09f05761204921817b02461f3c775409f83520b0415d8481248605ec0b38123080a5164075803909de305c60982e90dfe4ddca75809f09d2515a174c2bb0902490c09181a902f6193c455884308a6556c2ac85671dce1ffc77741a985761204921816702461014a2c80eb09de06a2091c03900b20f8492282e908e620b41768407024620e456444818576016404d80790902372c27a809d023651bc5f48dfe89eb01e403d8dbe89030aec03c8dc9013601e4922931508e613d404e811b0b8a22ac2408d8689eb4914174931500f212040cf44739046210c6a99542857711cc81e84731cbe0aec27a924302ce1014a2c80eb00720154239850d108e1b648e98073049204641e796730b661db2286c17302ce114caad8559079e510410681ad1e9913d6239850d057511ce15d82c1008205a4251847289cb3514a38957f21b911ce23982bb02d201e42028d691bfa115442287a3104a5264aa1816708e200746bf8c0502de03ac0d68d19022229dc2148dfb2af637fa239c2bb02d2048c98a82bb02d201e427284f508e612046c244f5a62a01e42408d5a88e7029c15d84e500f205cc6ca8167080a29240758d19035a0444909842914ee170c53584f52ab61ad41f0884510862094aa1835d0d3a13b423988070ade16942fa456f80f212042b744f5a62a01e42408d8089cb05a403c8df307c252643d096030f46211422984e5100e20b4203935508e61a742028a4901d601e405384f51ace044449e44f589ce17d2279c3910aa9133603c8dc8824729240914483ac42226a1f3c0c91add0aee03c840505760f9c27a848302f605e40b3817301d6) (q (ReplayFast.packedGroup 6 0x192c2ff81e9205d07c600a902e828b4c540a241e9a67e219c5d695ce80ab0154088c015211d03f662794531e610156088840501fa01540a3c429028d015602a88e701f901562028055085203f40a3c64f14d9015607e805503fa193c2ff8015028e3b8445a94a0828f17fc00a931514a622d4a4c40fd80aa03f400a8ffd1fba07a46dd803d028e234c0b3822e83d3005407e8fdd00aa051c020801503d23e240c5812f16d211dc4158f3b0f56526a0f4c015087e05e479d847d2c05051e07e814680ab0154088d38d002a03f47fb4055822203f40f48015080a0c1c47382771e5e39746b2804100aa07c41278e3a84ef161c676424f831608be6d4879f10562da20f8c04102f252e4b0183190f4907a600a8ff6822303f40a380151df6005498a8e5d022201f47cb94271b8d051e00a8ed1262a3f7207ec01501fa423a0a2c0151df503f60a280fd002a165c67e87bb120205ec77d414581fa005403d902e81fb03f40a2812281fb005484980151cee03f41448015028d03f600a908f0f2e101421281450bfe537c0239183002a248c2c0909901fa2d420d4c1792b561ea43d387f70fb60ec4166930d03e1067e183894c828b00540a29092830715e45334145802a39dc32680430bfe0054202808d028a112c99b933f085a12ec4028289211e45c4ae78471298e19ac0bc8a5318f21eea0a2c015028a0a240a3d3171bbd05163268043002a0a240a3908f002a051484c414799fa5be20a2c405084a160458980fd8ad63eb2070c2892a9a1ea43fb878f0596173c2e585d1164d037631d854b1a9d035648782c916962d1c5a640d3a9fa04aa063c08f017200d205ac7612901029e9e78642813f10a450a40918436012c04683312db6089c06e80e101c6229a03cc04f2b9e112c2ff92d50d41005604887cf0122031c04f801524f6029c00a80d5013e01e4202927b246206a405a401581fa0052053c0d5216d005605385c70352005205ac50f20050056048803900aa027c02783e125a2490c22a8bff0492211442188470462089441686d90426527c039801506760404231824f0fbe21ec05a8147100e515c2fd40a7814e05140f484050122509c07580d5013e013c03c92d124862ffc124816f0b42034c26a844907e610b432f8f8f15c643120a2c09f00f23302053c3b901aa027c03c84050352029c0c1814501fb024401c8055013e013c1f092d1248611541248845108e089436c821301f9060e3cc80d5013e4e3432590031c9e328c14e40a783520354048803900aa027c0278079080a4b4492184550492211442386d900e6060c053942701d6402492e83b901aa024441e84e51d25029eab083b9009e101478c8c39014d060e1f08405271a51f462f8ed5042623b20a2c04f1e32389461c844912cd048e2ff90ae81ab0244063809100720f840cf8145030605cc0bd816701aa1014048945901d6027c091822f04ee3ca47128eb30bf2484c4438f2084ef099468c92cf17d638442208d10845f060c0bd80d5080a027c03c8bcb03d3024479494711e49048e0c1817302f6059c202809128b203ac01c81a91c2a3a940d688f91dae562c0918c9a8353176404840d587c2024401c80d5033f490c14685f31176231464387a081ab024406a80c7a9da031a06ac14501a9060e9218090828b2af404840d581aa1014048945901d6138c04f938d248607ac0bd8173244e06b475940d58772024401c809f009e4b44921941b049205ec0b9828918223a9476d8e15011e573c22585ff0faa13743974091813e060c93d8455028a07a40488079108a1e8c44680d51b0d05162028079013e0514161818387c201e4048818308aa21143d18277045d060e04881a929d609f40a28183013e01e41f0840527ba1ec4418819e83530ba4229827d03d205140c180791bfe06a470542e984fa02440a28183013e01e41f08405108a210c416819f8a3e1684174819f1bf90ba699b95cf089610b4245849304ca1964a25427d88aa08be0f4809100f2211442187a3220208bca508612845f02440f4807927ba361a0f4c455013e08bc0f488450f46035493d8091108620b4a5984a1108a1e8c04f822f23b207a40a2818300f20f845cf8bd527e235cc291849f1b0109de1468bd5012e059c4268d94845f11540f4809100f20f8442288430f46440489a819501aa08bc3d1828d17aa4fc404b84bb02ce49fc6ca422f908a1e8c0f4809100f20f846bf8155051a17cc45d8d73012e221c0028167100236020f4c145013e4e34174419f82aa09f40478d9c828b11540cf822f028a024402c809f00f221143d181e901aa49ec6bb41e9ac421b1401f927b1b0d067e11781450122016404f807903d249ec0cf8455080a01e404f947d266e211442187a3220224cc125913501d636540ca94b51876177490e422f88aa09dc0a2809100f2211442187a3220244d40ca82ed01aa35dc8f4822e85db02440ac827784ee1152174c0791be509de04f8145089201e420282771b864b8ca3e42778d8602420a2c1450122016403c82770d8a36f213bc0791be907a64748dc2833f361c3628d76828b11540a28091013e01e4202884510861e8c8809109226a06540f4819f0f320a545d5867f129608ba0cfc295033e08be5ea8d8c83d321143d18145012201e443f8079294207a46bb4145828a11520d4c09f00f2) (ReplayFast.packedGroup 6 0x1934327808b0602079c361819f0c6e0e84353843f23861a0c15e84b2833f17fc30e864f0116079c1b383730c9a22741808043033e10dc11b921d02c615e431386ff201a1d544f289ff140227dc4f586970ebd079e30e864d01162274180864f0086067c22581e70d7618ec31b8741070210fc10f831f04ea470c11a8c3503020ccc23995b686670ccc42682890f971ffc517443fa42e238a0f3c61d0c9a15e40f343f5abf6579a0f3c61d0bfe010c327808b060208dc326889d033e112c06a900d03ce0ccc21f41e78c3a193c326808b113a17fc0218301046e485c12d819f08960fd40f3475594a205bc75b46b5963a2d041648ae68cf32afc5538ab1158219b456145f5874a580206ac90f0d8a19e442680d505921d3c3aa8b4e83cf079c10843f58086059c0c094090d6a0fd44308455108a1e8c274927d2c4d13a650b8a2b150a19b4541408b8c3a193c225822301160d242fa827485f729f45228a8314fe172417d408b8c3a088c326838506fa0d5c3a084e9011615f2274c5ff0c3a010c32782230c9a0df43a0823706260e148b1831f292a067c22584e903261ad40ab900d2be60ccc350453d8942215211bc31f057a09d487982370c91022e0c081670c3a19348b18249033e156429e847f10c2116442287cb0116000400188531efa3c7474b90d521fa3802430cf691e0e37ac85390fd1d0513a61c281810c3a088ca4a844b09d24ab2429d2df2ae23682426c84d0aba159c7fd484da01e15847fc483d82961df2418c2c51479174e50785632cc5174666a8b508b472ddc5ba874d1685067e2258437087617fc18385a3033e010c32786192c6633b436182bd063e0864195916906922534b5c837c833f17440c583070096112c66485ff29be187439087112c664c9ca4a868d09ea11948ae819e8ba310ec21b844b0b460c1c2e88383070a0e6c2e9864f2c6633b41b282bd069208648bd45d38c3a1746183844b0e4233b42e9802f0ba1168e183804b08ee02e40c290ab160a1f8494f842f17422e6c8b684130b46499ca8a8b0e866715ac7db8f0710c240ea068c9e913fa275c4f889f3066603423bcc7850ef21df2266c06304b6023c6eb84cc8ba3012c07c842f29b216ec8b48221004a17422e2c4ad022d0fd62e283f490470c7c1a48142903f1d245bb44cd811e1332406c07f21d2530a35bc0a918ca1ada223c0630c6e111c20d480194be2a4c3a88a968fff288c3ab8a308b4716ec2d147fd8c16165c1dc893b18424c5468047df803200ac11247db986a00d23cfc5670ac232648244795835e168a3c7d359012914f63268069011a17fc8a58639173a106c21785790a7a4cfa3c4cf2720b232ac86d4787846616a223fca6508fe298c530478384b6010c103873706ce1c2c3464765964a2c8c3ab8b088ec32b5c56c8aeb076e2bb2274c4e922951d2e031874a829b2a9c5618ac1158a28440a68ab68e9718dc8a4841a8e6f12a426b841b0c6e155a398c68309651cbe0208d988e171364b3d46ff99aa293a231c63708c51b565388a6f0e9229ca366c02f2a9d1b1e0e094b08d8b2d243a78b790e9a2d1212dc6bf04b51b0e7e891a4887f15f421f8a5b059228aa35bc043291602ac31c8ab88d6b0d1c53246a194b628ec1628a2a8d331c2c983877c8c8b1f5cb7c464389de2a02315c0ab147d184e89882b50c8918463c28731260d0bf68088fe505fa3952306c21d006a10ec30f45fb865617d621785ba82870af40a182748bd3012cb328227005e086407894a926f9177e1d683a90c89050e879814287eb428c78383f52075177652a815e8baf1ccc2ba87828ba7012c9ce804b29b2525411180f904c645b427a45d19b6e10522e2d35520ae414460a8eee8b8702e402593eb01f10b7e32782ad27fe0e8416f45a3a47615be9bd84148ad72e3c39b454b8e42188a2a0c7210d1914a62b48c8e8a473c5408f8fc483d307a4aad451f80a651da28dd00d0ace400a286c1bb0e76155227ac42f082913be8c2855b140d13a631c883289cf15a4a0644e5875a5202266ca552701128e01f89048907014c01c82c70ab64c5422995210903210c2f49574870f0e1c6f2447da34e114a239c5410af9118e2a6841a88c3128429a443f8afa285a215c053058d102e5da80a8880f15a40d443e780fa3fb21ddc5691d090e56004937286b7011406343518512203218ccfef18863ce20b8d06b1cda3d64779817120d90bf67a1901902e654aca4d42e99eae2294778405b9fe2016c767424f82aa2112094c04b060e062c09494d6845f4c7415a41e9908a217c4b241db8d2e207a088c24f03d103ee023812f236a05fc95381af19e50156088864f002a17fc4a8805503b6044432785ff12a20154132861d25ee0dd416d943b26625af407d41dba71a171c2ef81da83e3171c04d811a83b7046c72e4145833a076a088c11109f608ba088c0151fee00546ef8145022200540f8884921264864763879a83e30514088840503e251f400a85ff0c96219c387871f12c21e6417442ed984a308434642e999fa2e4a0a2c0151bbe138c0a280392a9a1e9436c891324790b0e169802f19d90a760d6851a84fb06ec8fd422f80aa1e54117424f8896219cae78689253908be00a908f028b00547fb814500aa08bc4a9801506a23b82117c0151fee01ec0a2c015028a39dc02a8015011a)))) (q (q (ReplayFast.packedGroup 6 0x15f400c8047264e0f0c031825b19922ee41119633243a0cac1848081020e042c20d81ab06f217743e289f48357187406a864f201a13a435a40cd924619f2010c019008e4c9c1e1892300c6096c9818cc90bfe251c01084970cfa04d410781ab21fe0cac06681b525b600bc05f8229043e0dd41b9878283571cec0dd80d10d1a12a47b140d18bfe1c441b0870a819b011c99383c300c6096c66485ff21fe0cac0da92db005e02fc114868d040e1c4416140218032011c99383c31246018c12d8cc9004203341e090ff2cae15e40fb822901a200bc0c081ab2ada17743908b8483ef011c10e837300521f9410440d18032251c023892300c6096c32280d10eaa07e2068c0cd00420064023806304b64c0c4a383c304ce4c9c1e084971246459487f806f00aa07dc1bb8235165603420fbc047045200bc1e1932719aa15e4031825b0c3a08d420d891b0c6e07dc59595dc846b018c12d83c3008e4c9c87f808319aa15e420682fa819b248c2bc80cc841f0c2439086ae819b332400c806304b600840fe89471246335406641fd808e4c9c047818103fa0c2410e8a5505de0d7c0d7816083fb0604023932704520e141bd802f0e420d7c2ee81ab2cad03364918019019a1d54023806304b619140fcd0c321763dd484c869b1d1d03360668021124600640fe823500fe083c108837903f108d610e8063008e17fcabb8415186a00d4306863712e907f606680210032011c0318cc9045200ac0fe807f2aee105440680d508da08be30c8a8083fb006402380cd00c6096c32281fd03ae0f0c491822f041e08440fc837114b628ac5228a7d14762a8425b802683f318743a586c481ab187431b86c4819b0084491916280430064023806304b64c9c1e18021078207e2010c0192c66011c4918cd50af208940158223113a0c2466485ff0042187c31184cd088e0de4595887314224322010d21d1772006402393270786018c12d8437004206041fa4021886e00649819633008e125c4918cd50af2088c44e8309243a018c12d864503fa4c9c66485ff046a033438886190d1a2684237840d16b6008417e40cd846a00649819633124633542bc8223113a07f40eb860b0c4e187406a87410c6e0eac06640d599aa15e444e80d50eaa19e41b6830e846b08d400c40cd819a1d941cb8788819b1d8424b80cd15aa4ae45b68b6b076e2cd2066cb41168a2cfc59785cf019908d6031804704b60f0c99381f9a1fe02020f3c473046a10fca288fb08397072c7318f9d032e3d320e5c1451c720664715413b80c6096c2dd90ff010d04d61338301079a04d41aa408b895e5492035cb73103e2dd2010cb4316420b245744019999217fc03581e70042248c33e808b0c3e188c02187210e2204ec0e280188277072c25484d72bb2546c13a87de803317fc31187110e42187c02187b319920c5c180868d292a135c39b951b003215148c4408b9246008404581c50275022e4918021011604ee2c08cc903ce0bcc035802103f2087c30c844b0bfe10bc2dd841304ea0b7c1119633242e12bc2a1830902761e0c34682c386da1c2a10fc5ff29be18743908ba283f312a4aec82752c66087a045c92300421604180808b0c320df48ea949503ce0c4c5dc91690896248c33e802100d6332416181f9085e125c39b84170d5e272c31c847f201a289452b82c5146d022e180949503ce0c5c179844b00d6332430e87210e22022a0edc9d9145e28a42538a20828729645308a41094e276a010c1e700d633242ff81430c3e188c02187210e2200840e5c6c30d19008625484d70aa2546c2a7802108c5050e0f3806b086e248c0ed8143038a0f741cf91fa838b0d245dc414383b6079c179806b23ba112c21b81430c32072c196831f23f658cc0e283a503260e020e5c31506220c04a4a88e30c7218dca45853302ae072a0a1c1e703b60bcc03591dd086e33242ff861d0e421c4434684a92bb215442ef84f502860cacb1981bf09c113d603591dd03ce0bcc30e872119921c4434684a9089613d20edc1e705e601ac8ee844b086e15bc30c827d065a0f340ed432da6f60cb42a884630a9d0cb625785fa83b7075c305832d17720c042a3949508c610bc5398a7114d2076c52b467d913a458c111456f83ce0bcc03591dd089610dc664861d0e421c4434684a92bb2154428681b5065613d6180949509e915ae5408a930eb6297a2a5ca5d2d4629f2270c7c5032627ea16fc89f085e15ba0f3c06b058219fc16f85ff0c9e537c9c68cc90c3a2f0c390871126f6022e34684a909e901ae0f3806b01163bfc2ff82f30c461c441ba86a7044611ae1a48236861f2a1c5418a2b149a2a14527868f0ebe4032035c08b1dfe15e404581e7061e17fc235861f0c46010c388806b003317fc3118eff2a3600640158ced04521d5440144738ad62cec7db430f999217fc04793810d860bcc2a58a5485e70bcc187831b0ffa09d4b05446b83ce022c77f85ff0c3e188c02187210e221b44239938100d7138433e846b08ce573c217806a8abb48941a38ce50eb62a6a035c415292a01ac90b8301063e25c2239c019005625d4112831f290110fe2b2855d1f5d0cce5388a670eb2295a11ac56d116e15847e241e7a5ca022e045871b0af2079a10fc437243a485c23788c30829079e04586190e36067e66a8a808117112c2ff861d0086) (ReplayFast.packedGroup 6 0x318c1ee880f127e0e6c1cf82f304ee0dccb0c86ed0f89038605780190042009c02383c322ca0154631826720ea1b5435d873b21fe5842057c5ff0c4600642169337004e45940108055089a038408080af046606ac36a40af820206e405781f881c30064216802722ca01543058627020229b45378a6903ee1a4431d8637146e0b7c5354027924617fc311802703b6095c1338021022a023423c935b0b020174a98861d0032015422591dd01c218ec30740e18b02109411980e1029904562ff8623022a00642258424822b17fc311933703b6015400c861d004e00842268115040608ca084c1090d19045633e844d266e095c32785ff041e0454190873b113e12d4343847f238217045348a6b0b92422208ad1a529ce095c1338047056a0cac084816d022a1a32107c947092e083a08ac43708765a1c10d86370229076e2ff81db0896188a071c87901c623c20edc27903b5080e2c0833283b7318c01341a99fe63ea483c82090351042613382572cae539c92890ff095602fc08b403181d63e92013c019085a04245368a69144a008400c88f308f229c452b864f266e01542ff860b03b600c4013863b03ae28dc162823483b722740ed8a6f0c761d5c51b82c52019009e52b8a4300620cbc31d8a370716009a084d33700320154536864f013e022652b8a690446289444e82c914de173c7f940218042193430e4085808e0214044925081c322742129163229e3182010c021089a17fc31140cd9fd6392c18c8f86804300840238101003201542ff86230c3a112c066805d22960a448bf8109196e325c66e8ce319d6339c02080e12c5903362ff862308961874010806f0202006402a8627043a1d0431d86370586080c2be81e7127e0332101c74105861a9c33986d10d060e841d786bb170a182c16a88d50492595c4a391a1093a0ba4101837305a20bbc563876c85df27dc4f389fd13f258a416fc5c90f0d0b4618582fc84070e0c10182fa85870df444e82c30afa079c8ac823285870df444e82d50f96251c1c0816703020ba414482fc843b015400c85ff0c46112c1e18445008e0c3c16f82f3113a08748d282d1113a111416a82c30782251c1b982ef2c320a24185430f80aa00642ff862308960c3c2be81e70466296c543874d15090c3e02a80190bfe188c22582d50cfa11fa185cb2d1d9d016e7f5805b1fdd0ba642682890f3e41841748e6a85fb3fac7ed80412a390bce2ff822913861b8a16fc5ff243a485c11f89d10c910b56834907f205a421c2ad84bd2a8e251c77c422fa01a0a241174109884a0422168c57d03ce293c11942c3945e27bc51842798032109211acfeb1fde3f6c5248f86846741a483f902d14923eaa010c5ff2c5e0082117d069193240b2010c019085a0082104d0630ace41e2010c0210e82187431d8a3719162892010c0210cfa0064080805503ee07e62ff81c50f8608dc1ee862b0d7a2b7c67541f78daa050e8348ddd21124034ad08e74815f0e8435d861d0c7602bc8cc8349242d008633e860b0042050a0d5c0ab0c3a18ec8a59495232a485a0a1c0550032040499b81430cfa17fc0d581db14e229bc36a8a250cda027a0f2cdc5204e09347ed41db868608da0d5c60b006329c45218a7314ae1b743a6803082872d7c59c81430e9a2d820a6ca73029a1d3c59e40218e8200840eb81aa829b2d5c5aa874916a5050e834907f1bba40b495e9086824b10a453641018c9e187206ac5790ba102d608d90268033182c00c80d5111216c433486e90c9617fc4d094df199202d418587330456178c99886a32a262f2434640b58c9617fc2d889a10cd2537c99a8cc9290202d43ae87632d7a1844134822b095a470a06ac01901a3192c30e408b8a2a4b2c46740839b360c7c1a490f3127d006627d80188103066c30940219496295c53883b714dd006666485ff00324c0c023806304b6248c99380210106160433e8081038a022c13183dd07420e7c0cd80d116161cdc2a0408b8bfe088cb19921d06ea0d9c24b8b850e1620545f3408192461604023932700c6096c66480810e760344045868d0952565a045c3090e420df41d28b0a8103248c2c0808104ce098c2908047264e0f0c031825b2606332402a832b095e0c2c96e841500fe022c39087110d1a135c05f85c5102a153c8d184970e960c1c2b5900d028620c40ed408b970a509430e4081808e4c9c0318cc91772088cb198309010204e4b1a84af09e6022a041c02112460064037857d03ce020c0e280cd04c60b441ee8a3b073609e2066c1c51246088c066837505aa1872066c1c51246088cb19921d113a0dd41b38373170a18740b1864f101e1f140a64083924600840f3857d0032011c993806304b601bc6648055019a020c1318a5b15060ce40fb807f13be07e420d8a7901aa040439087110d1a116c252885710b61fec3e39551024a29140f2837913e907e6206877511fa087417d41f7924600840d5c1e7106d020e04183110642008400c8063008e58ccb3a4083819a248c01081e70afa006402393270786018c12d8cc90bfe182c31381ab04c6099cb2b8083082a106c03f80d50e421c4434680bf0b8a49a40fb822f2a3507de26e945d0d6e073206ac61d01aa18e4350900c8107018c023810b0226020c20695f314fe2a0c53e8a3b0466172434885a883570334491802103ce)) (q (ReplayFast.packedGroup 6 0x2b2206ac04329f10346010933c819b17cc68d40b5883a0fea057c3251e95029e0688020813f009c0108beb06ea4bda044c3270111009e010864b024600844248021004e09ac32580550032027c30e92332c660de4a2e8d1116562acc5958c412c060a2495c409f804e0084325952681130c8c15a859e804f0084013805500321e64325860b0fe617fc30e963112461c44a2e94df043e109c03f80830bd6096404f80890b0215ac83a408998465134044409f80420064213864b0bd6182c02a87f3092e027c115873b100241d204fc0bf272d02261b295c12289020e998876b04d2088a03fc021124617fcb18864b033d01e60b9816f1d51009e010864b25550086305805500321fcc010871b004e182c02a80190fe600842ff807908964e34ae7804f01061f5428281232c7e0dd403f8229100a161c49f408380f2020c2ff938d0896469402780270c16015400c87f30042048c0ed807f06ea029c43a82f28107182c02a80190fe600843928055003201e4013860b0fe600842bc8cd5009e0d341ba82290b0e0bea03fc04f06ea088c114834902da0af418f939280f3182c02a80190fe6008439280270c16015400c87f300f201fc04f814d0c16015400c87f3004201e404f802700fe0d342ff84290286022430c963f0faa007c0b682bd063e020c39084d7028d027e305805500321fcc010802700f201fc04f80af0c3258fc40283490bed02be2ff819b29be5be408a409f8032182c02a87f3004201e4013807f069a17fc2148143011218643ea8adb08d658fa044c82316b501fe2ff864f055e050203cc0270c16015400c87f3004201e405a807f008e027c12b808906ea0bcc35d8875014f011c390871106ea0f042e68108813f011c057861903b501fe02a8019016a01e430587f30042009c1a685ff085229bc4798a6900fe28541a482bd063e208c11b87210e2243cc30c85192d0e0e4203fc5cf20dd01e6305805500321fcc0108027016a01e4023807f0e220dd435382f281130dd4053407f80aa006430587f3004258fc0134079869a182c3f9842914de29a403c809f06920af418f90f314d617240a140798d6207942e790631bb633a48408e73090641e2013c0270c16015400c87f30112112cae7920500fe02343ea84790246040403c935b01ba1eec2c0855d19e901fe305805500321fcc01087250bfe02249c68027234a015400c860b0fe600840928089266e182c02a80190fe60084013938d009e112c3d9812303b6035403f85ff234a06a4066817111de45f20d4d4e7040d0496027812500560de41144125809e112c42e40d582020226305805500321fcc0108725004e182c02a80190fe6008405a8089008e0354046935b00ba04941199531035207dc96e9657196e33741ac8a4918e907de0fb8619044648743d9963306f208fc3e28aa883ef28d42c3822483533fcc14481a881ab006421280d482e318642ff812b09ae180c3d9872110ba1a34b43917f04ee1f144f289ed058a279a06ac60b00aa00643f98021004e02d4044804702e218640ed91110bfe295c53780d520e9076e2ff8223044a1aac8d2802b0436180c2a44171803203862128a6c811302d4013860b00aa00643f980210bfe10a4070808d14da1864301812b09ae022415e831f02da1c8434696870b7245fca3c9495229505b618b832704e9051e34696870b7245fca3c94952d7d050e8318ddb21123fcc104845900722c02092c9a722222ee2070c42914ae050c0928619011203548888a6e81ab23cc3ad875114ce14fc53940b580aa006432780d500fa098c45882230b0e227451a80b481ab00640a340278c16015400c87f30042009c88885ff01aa573c070870f0a0a142c83a855d0d7625ac31b89792919038606a860b00aa00643f980e10041040699b801908590386ae784710dfa41ac82e81e920d9035606a860b00aa00643f98725004103560b8860b00aa00643f980210bfe040406a857d100a5be430c94de81ab05c4013860b00aa00643f9802101aa08bc070860b00aa00643f9802122221572080c60b00aa00643f9802101aa08bc0139111063e52042bc8429020205b40fb4171833e015400c860b0fe60084013911102e20dbc0ed857d03ce08cc2ae863b2b6d076e305805500321fcc0108171004e0de406a81db05aa15e4305805500321fcc010802722221574272820c82e315e400c80550c161fcc010802701aa076c02382290b0e086c888862702e2079c1198a5b0a96291453f8a8321da160c2e488810b4d05c606a8171004d07de5a98b370ea229ca0b8c94700aa00642ff91a503fa33540b882d083b744441248429063e52045378a5714e61d44834902d1bba39d40d5c03d2ae9067e2bc819e814f17fc1148587014d035600c802704c610a432780d4804f182c02a80190fe6008439280550032182c3f98021004e317c01595cf04461aac2ff96330932119c99f410188522c4c58c875b160d009e00c8055004e0224212810082db0a244264101808e089410d83c30446227453d906e811310a40448a1481c352041d683ab015902be02385ff0c3e487490b843b078608fc05340278c9e0b8a010c9230bfe188c057802700420404070814d80ba4d6ca988115838a0f72070c44b0032109400c8021004e02bc023861d0202459402a844d089617fc0708233038a) (q (ReplayFast.packedGroup 6 0xe4c0d7929507ba07b4352818f075a097c1d3814b07090eb6022812f04160eb421f940502260e9a21fc14b0dae4d94873431997520c62213c42707ba107c03191f311f2400a215c55b2ab6557442281491d49109e2138fdf200612f42ad95471da5109e1ee8fdf025e011441c842706fa4042213c83907be12f42ad94af0833401ca47900a882f062c1084411920602c463d440d9f1636f408f8ed287f70a34a0e8dbc87eb1af420c43dd802a3fb21dbc015040e3fb21bdcff70207040c1bd82e920850e963fb886b220208c21d0cf99297a3d221cdcfd1196d0e2e0c484d507150e661408e5e8113011c0448397acae04ea1c8c5631f3105b605c96db02d90deeb75837a871f0104910949c8333357c0cc8d5c871b03246b3407180e2433a1c5c38b23d10dee1bd909487171f84b0f847686fb09ac60141d3a4fe1f84b2c81d286f7032416f4379abbe424a1bbc001225109e613c912a86df156c25e955b1ede211400393f0861f108c48b847104d6005483d855b097a531c77b812f060e3182081c10305d20c3c185c01520e1040e081912706160c3c174810305a2344c1b68a8106de115c42191011f7e37ccaf08e8a86df013c484836f06e701a49cf96c72d524a7a1b7cfd1009e2424281950e86db158c7df430b820611d41748103061643321b3c55b0ac63f22081c30f057a040c18782e91a260b4485b855b06c3557422b8845287e107c19788f505f3210c88088450f460be474f432f88ae210c88088450f46018c20a877504e217c417cc2890f1d069601c842a82070c3c16882e906c2115c422885f0206107485b890b2d22171c1f7804f151610042cd847110ee259446086df0d2e1c1a081c361061e0ba4168810305f20af422b8843107e069217ccdfd21ae568474941a5834a0f4c52f81d7097a0d9c0c589fb018a0c1c523832f05f21fec40d8af5290e14e21b3d55d1b0a3894ad08f24834b438c70695a11d41040e1b084b1061e0b441b08457108a1e8c174804f06de0a2425e8457108620fc425886b0fee21143f587a303ae01a404d836d083616849b6948b05220b34ad383670a6a11f4081838d16b220643e981a502e6025a1b3c38f06ce521a1b6c4bd00d2023425087750a6e14d401a81950426479c890829106d90dbe9a38dfc86db0e6416695a716b20d9e40c91c50e5a1b949964361861e0ba416883518ab642da1a6c67109e10d2600396908687005419ec55b20d50ce616a82bc86670a04747432d8ac636aa193cb031a110c8e3f0888e8637156c6f6410588ae21143d1828f2826025c0eb9539000e041218cc577031e0f4c0d792952b6a0842187c2e921290c360bd81731e0622a47b2430ba9e20f4c15ac5772c820ad207cc7752d4e03e20d7c5770e3a0cf2088c1af06be044217ec4bd02f2157c33542fb850239e2179d6a11bbd0bbe67b8cfb1cee08c484b42df850239da168d005217e424416882df21220ba4b75905285d30a3c51642dfa1220b7c85f42e386a2115216fc2d3002a50fc83642d58092018c20f92c9279a4b62169d09102b23a1a168c28f283a37ba164c41d125254547e892b5122e11942598315064206cc162d3db233101c6038824905360a3c2f285a12d76224444c87a30f6e454a161c2811ce10af62bd864284630a3c2f7829b0f6a01c489490e522564fa4ad3862d046253cc02b839906190ad638e91d9009e11241e983f3252a15dc91c87850436052c8b58226853f55e420842798f6e210213bc041051e1854a9c4275851e17ccb4182952cde4672138c12f05a509a6160867f23b2112c4b0935083ab02d4920815281031d1c5ba808103aa1d248b28b7284b315fc040c74716ee5a5c8cf808083ab1d1c2d1808181020752057c0af147d08de14b828911ea232a11ac041048908ce0f3857d150108beaa48c84843f3f44678421d8de21cf4379812a841f2f14095420980d21cac2b0884303fa18c441f82910b42479c29d841a839706548f481ca840f10849fc4205977e131c7af42039a3a448a0fec0690ac21cac42588430c6221ac41f85a124b2106c218846083f317e414b88f51d5907dea5b82ab054e531451f41e58e8e05820edc2b91479071600c8e8c833723d442241618c3a1c940cf4117a07642c450f8e82822306040b040bf8082527204fd51d02de3c6c0b98eb48107419c81c807b1d0102063a1873d062219cc3694055a40a573a013c0b705a500860c5812f2ce5006649185ff0042192c013807f014e006430580550fe6537c99782470f324b8c10f8081010610dc04f40a78566451204fc1c709561bd2041c32b04562ee2040c02125c610dc3cc80190c1601543f9864b004e087c30e807f0bfe0234a6f932f0222091c9ad81b9084e020c2f585e104d2020439d863f0c1d02069ff8557056612ac8b0407980f205bc77a40278042192c2ff80a7004e015400c809f0c161fcc04087330c9617fca6f819b0f324b8c30e81c5043e10dc1ba83dd0446525411584ab017e06d42a88205022d029e04f80210c96009c05385ff03b61d8c04041db814e009c04f80210c9617fc04083a1290106a67e896dc82e3138c294416d8f9a12220a6c07d2bdd047608e829e828f148441741438b2e1eea0a0c42304e102be18d80ae824b1e5cb7c412389ae205208ac6070e150426047852a820300e442840dd8b2a) (ReplayFast.packedGroup 6 0x1d1c1ca838f0666005420b4431883e555c354813f0e4d10662118126882f09d4736439580c25a14030874705160e549ad8cd50af22c821e6d14f2662458ca84439584ea39da093c26b122e17ac998812718c10e3e2b380e086674d6c48e42fb84fa11c4aab42e5928a076a13bc2e520120b947ef82e503ba09dc727801510723fb463e841885cb0ba482196eb04ed09f60bd870325320cd43d3843110dd09de7fb9095050240bc0ee8e7684e712f49f988852d0506d600a8e6c80ff00548104071802a39ba030c07f00c201c400c935b1d1e403416890ce80e354bc030c061201201840da827700fe40349ad8e4f07ba327c031825b00e209f41394071a6b6393c0388273911a402a038c3dd0c4e3b4c7ef9661083101860da827700fe01c41728d130616433420f8063082a12bc8d585a10402096c9ad827d2b6256cc105957900c238941398e9e80c30124865829b12b600d4b2b80610d910b9603f935b05023a3c03f8277036a01c4140935b04620b948d585a11c3a09cc74642e580c6096c9ad8bed04f909ce01f8bb0846300549ad8e6c841716d413990ff28d901c613b80710416410c866838f216d082e13b807f2dea4d6c1cc4071836a01c49a6904280e309dc03f935b0416005422d9047002a01bcaef82fb117210840388e8e841706d41e9807f0aea09dc9ad886504160a3c88287a90f421fdc435910105f610841d3948f2aee12bc25485b50b5e0ccc1728b9117da08c469b4333ac82364a17dd5df05023a22105c015050239b20ddc1b12dc906d603f82fb06664854801827700fe0ccc17d900d201204bc2ba83d30316082c0dd81b5032a590464f944d26b6111c00a8e4b1e720a34001433380fe0bec8068277079a0ccc7f3838f20250cce9ad812f0aea062c1e9820b032a0ccc1ca8e491fc21c7484689452d190cce1468332879b138c097857503160f4c10581bb2c82327c02283dd082e1e1438b8307257d0e56097804510720df48034333802a32647ed42fb84ee01fc17d8395219a4d6c19943c1879a0f041954395a42a062c427812f0aea0f4cb20820b036a06ec00a839508c6111c83d4463802a04bc2ba818b07a6082c0dd81b52c824854427844726b611861408e6e872b04bc2ba818b07a6082c0dd81b52c82213c1ca844706150e56097857503160f4c10581bb036a0654b20884f289a4d6c1ca844780c6107ca369405082a15348aa4395802a0a3c7368015088a000e0b9890300060e5217dc27700fe0bec86682fb002a04bc022844708b50bee2ba82fa88b75bd48164447a08e577c1be90c8888b38b41408f5a887f1054abc87da84ef09dc7fb4417808a04bc10581b5280a052c07a86a5257d09de03f827726b639dc1bdc01906f50eb677d847b205d0e4e168903884ef09dc7fb437787a615d41bb4151a6b63934a268f3b0982054213ec575083e0e4c2dd90ff040209f20a8c059025e062c105819502a2000c9b94393a91e1ccc0318575083e51b420a85bb22aa12bc1e442fb87a60bea13bd09900fe4d6c73b827706f70b4484b437783620604106427784ee01fc1e9908d0e3a423a13bc07f0e6615d41bb948f07a6175c84691550dfa1c5c8a6946d212a424c817859504ed0dde926935b06ee39fc8328f6502e624021bbc28126b639da17dc12f082d09e67558f051de2386c78184c107c209e20b0d09f05f63fe2070c01520d501fe07080dd02c20ddc03f43198ef60c621bbd3030c160ee400a8ce106ee41d219ec01520e501fe06e80e12606058403f8fed002a058203fc33d002a01fc981852721090cf600a837b26060cf422b88450f4641aca508ef286f7005403f9303067a115c42288f5002a33c40a1416182c203740708cfd213233e41bbc5770e320c6662e9437260905867fb816101ba0384225804926c201fc84b909305a239dca1f905d0b4a2a3c0e8c5bd277a100a0b0c12f01c203749b0807f212e424c1688e77287e48a482e91572bc9038606e831902c203840e8900d1fbe0ddc0c7864686ef401402e90032b3a306c76941d181ba182c18c83b902c203841bb801503a240821bbc05d08423f44b5841d180825bdc18c40e182c207b4070416182c2074219cc2d12089058606e8bf102c107460e8900d01ba3f7c8019315202e3b4a0e8c0dd00fe074474382d12181074618c80dd03a20ce47718c1520790ce603f8e5f207a411414d886901f63d220e8c31901ba01fc0b09017067207441688e8486733c44ace90b886330374a97909885a30a6c2fc828911ea22f43d7837683a700548129023035f305476f40e5830e074a06ec0dd0206402206ec1af05a20dec081833907ba03747c580e52916231c1d482bd04be04dc20689e084bf0644ac840e59b7a147c72740dd875a097c06e80e508ae211418c87a3019201a47e889331b723b3487b804b02da3cda18cc8450f4624ccab18db91aee545c1c58d9481bb3e146378c6d1b46032422988cd1c6e211406e875284bf0eb412f8393063239446df819d2859097e7c28f8d18de31b46d180c90082233412f8e368673040c1bd81af087e0ce41ee443f87ba081c7ef84279072401a1d6c5631f1506be0d7837b02060fea1a4c5f3069222ea1c9c0c91fbd0c667ef855b008236f47278ca1193a233412fc0dd2c5906be168837b0206403433f8427063215dc1e9871d0f02))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c097818b060e22a40139493024a067c33d8cce804f0184035812700060054097818b060e03d42388271021e00bc01388a9003201240218445014a15d428692c70882469409dd657044d029600a80a520f6420c0b98c94814b105c0b980ee800702940358003287e4172001cff7014a018403580030cc24c0c83382d11cd5000e052806b0032000c89380b2800700640528061024e0f4c03580490086000c2ba924d0e66020c1448e6b20ca417c7ab827502e60a5437e80972ade1dfc3d4824902964ec2001d09100d6029400c80610512010c09d8e770502427c0018f648277012482e8063083e10540f68775022f57ec09d40b39cd60a0483240a59fee029408b80a500ba018409383d30402063c38e92950aee452c10895b51c5102961f0840500c2049c03580a5016607447fd8f3b04ce3fe426081512002126c1a9880882a301ac1338ff90aea0f4c0a8426788920eca0a8c0191ffe0f840b984c102a23b4401f81dba7e61e8497d41d1814a01840ed866103a258f484841d180c2049c0ed866100d6112c202804904ce39f474085a5202e0d4c15c81d105122bf2133c06103b60dec33041db814a0184093806b0032080422483b303b502ce0528061024e01ac0218377121a3fec10082050cc102967fb8061024e09fc3308267202e09dc7ae8efb02de02cc0528e7684ff099c2908061024e0f4c0358043040211240c7871d252a0fcc2bb844109a609f68d28eb112d608341f490e729a9099e030812700d6010c48682050cc208047fb4205915224340c083d30e36573c1a683c3170a0e14088956d2dad0806100935b040a341c0924205840247940ca805d22960a4400c8289295a4d6c1f08205024a345c68187f118ad082e140830d1201080600c82df2129076e85282811cf5000e0d0800280bf076c200834d00bd06be35c8e28825b01ac9b0948f00d6107c02480610086198433181af28da04b48d586bd04164c042008437074e56c48b641ed84ce107c03184150eea096c2dd8795260210dcafb41af8baa46aa041c41f00c6105425782012b62020a03dc3431d0d01ae03d81af00d60eda0d7c1af00d63f7a0d7c06b03da09f40d78061024e405c0e9804100d623620d7c06b03da06bc13ec061024e09f40e990171ff24c54768427d80823ffc2f9828d227907b60359006835f20e4804407b9fee01ae03581ed00f606bc00a839b024a149c81541af80f640ba035c07b00d609fc00a8207035d01ae0358061024e09f403d80190732410a13fc07b1cba0e4c03d827f1cb901ee03d814d8192006408bc3c3029901eeb75807a8107018c12d8047072d01ee035806100f60ae40418e8105120d4c14d82ef089a195c08b963d129239ec10e872b15fd0bbe0308663170e4a5214dc1270cc215dc38c844d2c36063c80b8e2f155d020e03d806b0106081c030812704fb19840e9c719089a2e141f9408380f6287c041407b80d60a24030807b291e48d4093407b9cee01ec82e41af9cb60a041689043003240aa035c06b053609f40d7801503da408a0d7c29b03da09f414d935b00d601840e981db002a06bc81241d380d60a6c13e935b1306074a14dc27d1cbe0a6c13e833885d3005476f959920590a6e13e8e5f04fa09fe00c8281208503ee14780fb012909f6b75806a83f30f243bf419f8ede1dc2040d5d90eea4a7a035c06b033e40c4040935b206609f400c81f9207109f60308747024e076c7709037051e09f2040c19f1cba02040cf8e5d206201ac81b870304e909f61d6827c833f01840358747024e067c0ed874726b615e466a8497214229d20edc05d008a04bcad1419f833e09dc00c82b90512076a13bc01906a60a5474041db928e125c8508afa833f058484a806b051e01043818dcc824f199c00c866480d701ac81740fb8f520e943d0408180320e4a035c06100d6020409380c881030a24030806b010203ec093c657213103ee88280898f4244043d4886b0fee0bbc84a40818ca24262035c06b05120204850878c8103032400c827f19fe1094b3b948a80d701ac84b8a1f1ced01ae00c8379212901860358089260601ac03081e52c7a02047ef806100d600640408747024e146c801900b0bf255749068ed301f63cf2093cff701030204044930300d50206040806b003201840f2935b057259b4b759044811302247f680151fee0226035808926b607940304089811206d4040408980d6006404d8081002a41cc14d8088810301ac61d808100c21d1c73b935b033d022600c81da81030dec035c06b201201ac689827700c20ba4a1f841f0102049c9e68e8b01121e744b98f0e8113018c2b090bf082a12bc16890cb27460222093c27705d201aca1f8e8b00c201ac13b82e90102344c1b0833308ae50fc09382d105f1049e3a3841f024e018c20a84af04b650fc2dd808907820c4439d851110010d86030806b010209dc68982e906660d8485b43338ace42da174c08100d60c2a040d09500d709dc035912701020ba41ee408185d23fda035c06100d60ccc030874704ee2a540408063083e47cc218408180d60f7404043338e06400a040cff700d709dc02480610e8e0e5420c83330dfa1c0c1e6806b287e2392035c0610e8e10641c7841726b615e4040806b0d76049220bc01508c10cce030874704ee0ccc031841f23e610c454a433380c2) (ReplayFast.packedGroup 6 0xfe401a40d386260c540348fd1011a062c181926b03d603d4a8a841b07ee107406941eba4d607aa069c7e3250e034a119c4652b9d07ae0268775096600d42458305246d042603493fb021207ac118d5150836107456e420baab6212c421886b107e0ed4250815084071074a8a8113173a16d47e881530cb2080c232826f275612ca08fc11f0fb108161928113083616fc2c280d2840710740a98d230bd5080622586030aa24cfc2a984a926a61c5439f41ed8896180c94b84f9253907ae026915b091612ca0f4d49504b5074e245939480ab015401c868b28d638f202ac7cf0bf2074c057867f007207a43458e8908aa211442387a30db23794a50943b25d201540f581ed02c2096c0a18e1083db38845fb814283d7138c290855b2d2215e4006899f1352173cab841e989c6115442288430f4644046f2927d25da38d45fe81b703d5074e057867f09c6067a07bc659083a112c0a980f729a20d3400b92752c0902be0f6867f0f9e0744100842d015e4cdc0e940af8402115442287a324fa059c21683cf002a138c0d69213041a15e4057933703d10806185844b162d02be0c083cf0b6606b485595cd026210dc220835f015e495c67741ed83da00540fbc88d1cd907b60f6842d266e0c2a0f6c015061607b46f296792942048475441ed802a1e8488092ed1cd907a600a8c0f1ded074e00a8f5b02030e1c22a409f816604040e9809f28b23f020e9c1012b0a02cc080809f03a3516407541af802a04b204fc67f024a027a0b1c6590405027e0468015043e058c19e80692a66231c89194151ab206540d9809f1efe13048d7828d08223c8a04fc2610072138c2ad951d013e059c366960a82c7029400a908b0a1e2f2a0a8c55b0a6d049693c8051055e0aecab841018166049408081511a6a1f3c0b1419f890a10e49998265083a179c48b967925ee485c09f84150d5a486a0b1c1d7219634e40cf943b219d04be0b1812e82a304943e7801903ae06bc00c81510072014c85f8d330a1230547b881b71e1d054600c924d1ee200e402981731bca4dcc3d081952202578c0a841af9a5a34c4866819f8072159ca3395212aba1202097c41d082604ba0b1c653083a22b42d88413095e2c0c4d0825d0bc905860d884db23be02f626d8111017a57e20a8c6550dc104063e78100825f194c20e8735064d04963e79459024904b600c9070824b3f0408bc0191f7d040674680191d1503f615085f909b6326c0b1819506ae43ec17a40b3816619fc07e94591b9103f607e81011b4a38e408b868b1f45045e0968da48203482c1e786fd18460d5c09281011b1e05cc08b8dcf0032405c6e88dd30bf212e4a3341178be60a343f441018202115442288430f4644046f28116824b0054271944d160a0494812847103d10496025808f160a02e423b835f253e34149354101879e308c1ab80c502020064b198249007255d43e78e66820333446668e691ea605cc6f287a122024a24080827b242103f600a80fd1b4a371490583cf18461bbc09740fd860e04940a892f701d601a431380390096115442287a301fa031c56e883282a30c1c90583cf18461bbc09792f708523034536412fa82a3c4ca454125802a04947d1812d80321f3c7d041258736482c1e78125184655fc3778f13291640aa059c0b31a563b8a090c23d0241041688092ed1cbd02ce33f80b302090496a0a81ad244e40aa082cc0f1dd61f3c6bc40b389c604b405981fb024902ce059810502f6385c3458d7882432fac32c8265024104b600c8c0f1dd904969218da4820b303c08241179b1e4bb471541059c2e110c6bc40b3802a0e6c0fb865b05d202965e1912281131be409540838032411203dc307160a061403d8cf316fe29541af8721070501ee18385c280f3049c11940618e8e194406e405f80ba070c194835b08ba353a001c06b00062ea40134043831e133c49b857323b61c4a013c05f004e010a02dc0152aba3b3a021c003025a0f72013c027000604b40359361020a010c001812d20b9010e013935b000604b4035936100c209ac01081610512010c328837704f2022494c404380d6000c9b0826b0512009c9ad816108460084105805a804f017c001826b00d60084211891708e204b4013806100d6000c021812d00be09ac010801500f201ec737955d1c3101e6035800326c201e414090be80f3017c0358003025a4d84052830e80bf01ac001936100c2010c09681611fee02cc1058e768087108c024804300bd016e70d8e7f1cf20bec7414027802a016a001c07900d60184013866100064c0c1ee407980c2049c013866103a60184013866100d64c0c0418003002a01840138661024e01ac021820500f224aa041c061004e198480b8126804f000c030812700d6010c00c8125004e04bc031841f082a020c3ba811704e20544801842b200905468098edb182a406a097c06100d6049c092802707ba000a092c3d3008611240c7871d252a0fcc2bb82670882134c097805d024a06bc8a5412f8aee1124b0d827c804f000c00c8061024e01ac0218027287e107c0418117025e42fc1a884a3065d04be472836f05a5045e20f8063082a1dd402481ed022d009e00180152df6000c00c8027020b0c2c1408230804f000c00c8027002a041483d90831dee0d44aae41058006005416180a586860412013c061024e)) (q (ReplayFast.packedGroup 6 0x1a4c7e540f1950e013405c93bb068e293c1df837506d62bcc07881072b99090686a8fcd2bc23a5a0ddc3cf047209dc66a81ba84734bc4ae5871b070106ee1e78277037508ce2ac87190cb60c62105c62304b64d4a102c51d03db096c91c41eb83ce078ca8e41bb8af23a140298b7d2a41067e7b88e8b1e1e43f485f41538cb618820a8c36d217d01561b390d08037006c02a8dbc822746c497a4055803601541ee4101841247ba02ac05500363f7a02ac01b00aa044c0cf810100d2522c463819502a21e2c22c84e3108a1e8c1f5927c82a3067c271857b028a210c41f81510942106c31c8a8082a305448024113aa6604040898019028a21143d18039294222ec76d4113a916040415882b3125200640348fd1011a138c33f88c7281206cc0f594e30836525c06e87470ace2472080c1010376067c0a9841d0226231c0cf95150386150c47f8f8b1e7a402ca5f900882a71074a8a94d102a604dc2068465118e1a7c4ef41bb820201a4a2182c882bf1eac93e4145aab64012080c10102be05140cf806909c6231c10281d303da1984540869f037508160c987c5026e10344eb41ed918e01a47e8808d09c619fc0f6834f03775b1c20d415f80d21e2c0a2c1010227138c2e981130af604dc20689de80f3198406e874700f104062718101028a057c10580692d7e07a4b19415f8c16198406e85670e8e138c805857908ae08244d188432ce23d020a2c1010c1619840349329028a5134803930903d258ec1898cb3048606ec2888a34828b06b403493290c16198427180dd0e8e159c381814503024f6c0af87e30cea463a0a2c7470af22dd2080d415028a04047a2414589c60514102820b88aa21143d1927d165a3794752420580d2023422586032d7e3f44271867f252e07b4238844109763c4c10286fd0e36146c10542058316186c33295590aea0dfc0768b7a8403038cb6d41e9863e481a0a2c4e303d2522c9ed814483d319fc02680691fa20234a4588c718ca06cc9cf96c70626106c3ba8240839b082406e41bb8aea06ea0afc06908361dd425984dd02bd015600d8054837f0064804419f8ad23e2a02ac055033300643e7900880ab402c3458e4e8037015400d80b282e322148bb40b3802a375204fc2a124b1006e0598055003656140598055003619fc04f80a50362365413f8457000e093a04fc0b300aa006c66d801b0cfe37d4052809f1be604260088daa813f0294084809f09c630140bd8d7481a7522c0348d59282a448ca9980d2828b097411984b2815f00646f9401b803605140cf8199015e138c0b88b630be60a34af480971e621e8426088de82e30a34af48ba7036e28b46ba865502e25572057c0af04fa09c20cccd711b6a2f4c6958c430332361a0cfc67f003605146fa8d671be6067c0b0828d037e211422b85671b2a37dc2608bd50caa1e844a793f2837f05246ca419f9be637bcaad88450f460d220ccc1b71b3d051600c8df4815f35bc6d98c431b39006e33f8145003602bc0cc819f0ad21b6c6af419f89c62d8ca8e84570002001c4219101159e3574b388d6e8333138c00d8145015e2d8c0c28193040902be271819f015e06c4aae81991b0a223415d419989b642ac0df81b708ee0c5c5c08412815f136c04780af033206c62b48daa8333136c047933f0896180c31384e3266e573ca1d920508a6160418e8a83108a29f425484af04721e8c53f94a12445006e0a281990036189c2258185036215642b38d7d1b2a2ef46fb84c1235e495c32d92cd032a1104ad882008363114c42287a3294235f20c2c143060e07a200dc3cf011e136cafc81810362477c00d80c1030a06666f9888d1acd0616225933f2c0a4d4c87a86170d5a0e120a2c27b030a073427184e70af628246f781450331061613d84e70586061413781791b5509ee14a827b058737bc13c82bbaaba356a13dc4e3033e09ec6a5829504fe115c003829ba686210a14ac55b1bdd09fe22b88450f46313c6ca427b83160f3c31380b906c657ec3a28d6704f6223413ecbcf036d09ee13b8d211bde09e622b8275108509de38d865b107a0e120d3c4bf034d09d688082a12b7a3022138cdb31a563612137c4e309ce164a102c9fb09c6196c0b8889313e902be2718bbd03d9027e8de883a80ab02cc02a809e81131bdc04440558f9e081402a80af0cfe09d42b4867f015e0154102826f014a04dc271827084eb029446381c308aa0e1c798427180d21e2c3e2819313ea275c2c0943b006509be3e780af00aa081433f80a51fa20234271826f0ace15a47df8fc3089607b4220925684df02bc02a82050cfe02947e8808d04de51647df426f89c64a5c0f6847109762e1437e820b892a1152102c67f015e015405282050022231c0ca820b1f7508c67e881428213042446342058cfe02bc02a80a509c615ec2778069011a189c4638113026e277c019844b01ee08c4102840a8463138c33f80a509de15ec7e88069171a0f2c52d88c7037a522c632808d0c4e03dc22a88450462106c3f1943b0cea4ef43a186d114ea2a1c5728a828463138c277857b11fe189c259834f0cee1a0c232933f0e8a29d42f68a8710162b942758a83057a2a143b486d0822701a463288c7011a0134b4480350212102c0898230821306140de810884bb01a40469515083610743f18add250e1a1ca7e812b0186) (q (ReplayFast.packedGroup 6 0x42ea08fc01506b2047c83e9533282a231c8698f7b032a131c8d791ad1e35047e00a803d07de047c68c842908aa29b4423865b0db24ba483f8d5928861d0cabe9076823f0fbca998d1903d5042600d810921723a3498a8d351492563401e8455293a06ac129884508e2092408c93d70f46487461e94990096137a067c1d7007a52740d582532b064f5c2ac80cf1bb1042600d803d07be1154422949d0f465264084810d89da4d02084c68b1d0903c60b3801c81a7065408c9518808705a400dc0431b7a010c7ef801b0086066204fcfd100d211240468633291631ac31e8bc88037006c021809f23b219fc00a8c970f9e4e9c7fa409f8cfe010c04f801b01ee11d43e780d301e103de7e8806923b2013c046927b2b9e2584a1b8777291a5b6c6a883150642043416240f1a03a198480d81cd08a9034e23a8fd100d24764046867f099e522ca469287083612a49a99008813f010c04f801907f6402204fc0431c9e010c345900a8117063cb07401b8086006c80140438116010c6e44091aa6607aa045c0430166010c00d808b1bda006493d8d7d068237ca045c67f0036010c6f6808b0122080c6b340919be602446b381091be9024604f8d672a66024204fc1c11acd022e33f8043003637b493d808b013e37cc6be80f701e2034a07bc03f1bb208cc6d582451bed03c6224817502de2e9c92f94370e71034e0b380f6813f37d493d80d301e237cc8ec896102a61154425886b023e58c485685ed013e2f5a0a8c5f9013d047e5e390ac81e306ec22a88450f46092c0b08d9c81a736142fc82a108aa212c435862f02a63624b1e872b1b01022e021808a81770cb46f7408b911a37d2040c31b1bf101fe00c90b68087020400a902100fe5614021408180fe010c00d867f010202ec04580d301d60abc00a80e11a5e03c40ca906d023e3bca078cd2f002a2be2069c0eb002a41b487b8f588117005404581c301a641aa045c0e10032022a069c4cf23be17f205dc67f003601fc02180810f9e006415791e701a605447e88453108a1e8c93e80bb01e224cc0cf8d2f1e1d067e0db87c081e3059c7e88069011a00647e4844909aa523430291d91a9a0814b7885168177059c09e816f017656e476440bb9fa201a4026848f04be1a548ad85f5073e02eca7187130701034e7e8808d003242dc2248f4725e9022ea0e8455108a1e8c93e927b14190206ac28907085a49e400b9585185e0382021c07f008600649c3404380fe006c02180150032034a021c01900861f3c7454043808600643e781d91f7d010e33f801901161f3c7458019025e010c01c804f1a660f3c0c7927b016a067c7c7808f09aa55b458a8081225e0cac3dc81192da502d61e786550569022e00c87cf216d010e22484cf0ae6476c0c789372c1e1c8c2438f470086480c01585b70b1501fe00d867f016a03c481e820b00fe41141208015073610bc5ce95150462113404587251f32090c26a8189274a381a121c039207e5a7c7a4408b889a023426784a902561804943935321de479c38f85430116088a118c2310483053c0f5c42f03d5082e822903d248e082c118d04300223e62105c01504161f3c68c90288417058c9c341eba2462e74a8a831506264cea0a7c18f079e15cca2041058aee0f6c32e80692a66448c6ac86cf25e503c605a9045016a11540828842816b006c05a80e105260054069c455108a1e8cab19070816b03c400d867f01a61f3c05a81eb029e080e7e894aa829f00e40488069011a054422988c5108a211c3d186d924fa49ec0198077009e09245068591037a053c8c6841a83d702d40f580392a6611545ca941b108a1e8c93e927b141a070c2c841d5899e07520f5c449011a133ca468fd1286e18042678fd100d20234a4588c7250e106c0eac4a90a861ddc38f8514816b3f44046841d016a07545ce9515291a16bc0f5808d1fa202d4a46841d173a16bc2da951503aa070493b8449095e1824344820300723efc78790cd02ea0912101c65d0ae20f1c19f411f8ac6047a048c04f1fa201a404691231ab2522c4638315062609840a7841b15ba4a1c3f18035291a02446a8414f869e053a0f5c6090d0637820e0c41d173a16bc0468fd1016a5234a8a953322460c54398860881a73f4433f87cf03d6034c10184ef08a6013c42287a324fa08c43e288c7178607040de938b225e132a101cfc921a2015487b8f7911d606dc78c40d383d650544638195041643447bc84c7235e034c78c41eb9fa201a40468b95040642dc027844b0c0607aa101c203216d082eae7804f1fa2448ca0a91ad29160c54130825d027e13f2101c06929a2080c05441ebab9e317c2968add179103c600d867f0f9e03c47428e8b23b225845f790ac81e3006c07887cf0cfe07ac267868b2196573c4be8d3b248106ee267857323b606ea0f5c68b217106ee2b9804f0892573c3fc8269286e144c16b825504c20834441821081e3006c07881bb036a0054446907283770384149830a81e3006c33f87cf01e1041e35f83f481e303c422a88432202432c9768e8a81e303c408380f702ce490a07bc725128215fc07b41078e4a112c0c7803901ee156422b88470db225848ec92e9041503de2258e9c81e303dc01c844b08aa211442187a3220249f40b381bb0af613bc15e865b03d6572c543824101e204dc4ef85230e56) (ReplayFast.packedGroup 6 0x4f2066c081000a027c00d80cd01a64c0c7eb40d3800a01f4981817900c6107c74f90df0a7a1052066c00526060334002807d0102027c00d8e431f9e0d9c13c40cd800a4c0c002807d0102027c00d80bb1d36249ca358843000e302205dc92728d6210c0009101159d0206040809f800a107c0318027223a47cc94691ab21de4ef4aab401b803600148db800500c6107c0249261087646ac14f8414812f018c20f92b28037006c040c005083e018c01b826326fe01e620f8063082a12a408380492aae14b411180ed027d006e002841f00c6105425791ab006e006c305810700924b24946892f02665b444b892612aae10dc07387e107d627ea019c005236e01e200dc00523560b04305828b251a5b445164005800a00cc0928dc8800b043400a81251baa054c04f81d70102025ca7684e30066006c069828f012a001422a88450fd6077c14794130be6052406640978066006c07780d28103054c09280811bda00cc00d948b052203fc0a9809f01a60a3c092856702b637dc04b86852401027e07f80370176047c8ec809e819b0334142817d22ed054e0698457108a1fac3d1948b05220332086c0330036034c140815281ff03fc086415b824a05cc0bd8d0c8227044c2aa4153824a359a05dc1250175047e092811e821b04946fa40f7a22a5a0c34b872926da08542ce85aa81a703dc18580f701fe034a082d287025503de08280f7024a006407f803300360b8c6b84105824a37ca07bc3b9024a37cc0a9810d011a01a40a980190896121402795cf0066006c16080f72916180c0f48105277a1f8c20d84a901c64a7c9cf4153803200cc00d85271ba100ee126803a824b00cc2ec801a821b00cc00d82c1003202340278372820b013c0348fd1011a074c100929c815f0e4481f403b80761eb201ec2912add00ce01e803302b20432019c105006602ba086c10d0066049401e414588aa211441288d11d090496160838c823f06c46f6410d803204160198df501ff149c01e40f9803242e206ac0191f81034e00a80b3803241ca019d6eb006501b685c93151e2100f601e8033003601b4a2293ca80db00cc036801b008237b4a358daa80db00cc03680b281030a54040406d807a00cc00d806d01a6006406a40d381a60356a0a809c81a75114a0a818101a60f3c11c811b0b8e0fbc21782772c4e060a069d44d1bda4c546be406d8cfe006c019803d01a604341f795332b0a07ac0b181052a6601b4a4582912b0a08b470581251c19034e019801b01aa062c06940d59b2a010422a88450f46313c1258d7e81a7010415f40cf8b8e046a036c22d1c0500f66de80338066006c036803d154a4022048c44d09aa061c107845e80db0244036801a817f133c226808d025618047e888c700d25b1c24881d50835024601980910036400c5248f8a812300cc80180910066006c01e83ef028a21143d188251bca0fc479e8471160a4ae2048c0330122146c00d9003262a114c4228ed30f4651346f28f3c81230244019801b07de405c95c80be812300cc00d809107de0f4c069901302ba32c4657901b2ab650bc06740d38192393c01e80ff29d2402c03090068123006c01980c90aea0f4c1f78e4f0122059c0c592b92a8a057c4154091841a034c10840338122006c019806d807a37c2021c0d503e900ce08f8091003600f433f804301f200540198169210621b442287a3104a5264499816716d23bda019c67f0036024408f804301f205a4036816121ee21b442287a31266054c7598bc300663ca4157844f035100ce1ef886d108a13144088f250b1e30dc619803d104a0fc434e81d709c60fbc080815b1e56130c38e8709006610bc09b8aa282a700f40a941618122006c5b394f71e41054e4128c1e80db3f4485f886d108a1e8ca4c96792b7209945e1859127160a9c03640f981f205a418540f982d203e41f781531f7d056e1ef829b08a903e607c8fbf17165614082948b118e0a440ca90bf1ee2131c8d78f2b024a3ca207cc0f91f7d054eac281ea81f3012c13280692246063409883d5060a03e41aa87732a2904960fe84508087006c00a804302d241c2021c125023e006c021815300d21e2cadc924482a7010c092801b0122047cb79803d1ee2545c3d28827183d049608f8091003619fc45f84cf037215cc931815b28864b7453b82ab002e0094897832b07aa462ca2f411f8122006c086d4450139042644a94ea81ff17bc22a884b10d61acc4219101007a53a402981ab04a61e44a42927101fe0cec15282a3135d024600d80910032027408481251492006445f410982d201fa048c1090086006c33f811f02a6058408680910b320fbc4198add262a33b47884091821a00540489072821b00f41ef8455108a1e8c4129499021a0fc2048c09102c334640e881611a3219640db81e5038252e4a1d8fd883831e8c42281bbaab643020dbc1611a32196466d803d1f82078c7b98569098255ac43141619a320484a2c802d1e61054e0a9811e81230fbc0484153a8b23efc00a90712a6650540a988450f4637947b84153aab642fa08fd0b72172038408f803d02a6058422a88450f462094a4c893302ce2da4a1d8f1502023c720ccc16716d21f120b0cfc508aa0824a1d8fcc82a7054c08f83ef10662b745ca82250096336c3e2924482a7047c7dc8121007a59e4a1d87c5048a)))) (q (q (ReplayFast.packedGroup 6 0x6c0028263000e22c45b2921d04261154422884b10861e8c3f5886b220224cc77785f905420bd40a88287032a065c773835713ba3a9a000c0b30082000438680b30082000422a9245293a2114238882500860664582953e80870014131801b008e02cc112821b08aa211400080eb00c6182c1dc844d00864f1c38f87190afe07b444a4043800203ac002806304b6133c00d844d04c602cc30583b9278e0424285921d2736048c02140b3800e3e64000c0b300021152059c0b30082006c003800500d6098c057801905ba011c04d867d023658541128add2a222862059c007016640f422a884301964404003800500d6006c00c82dd04c602bc33e82cf079e063c3928239052211fcb46935f032a16447aa40b3800e40f4b1e801a815f196ca18409781f2006a041c01b0032473a03cc01900f101c600a80b30035017e06a801a806f001c041801b806e5bac00d9009006e1d9c00240378036001c821401b800a00dc103801b002a00140ee80db1cd900de01b801b2bbe00140ee80db1d1100de00d800503ba036c0b48e4e8037001402f8007006e149c00d948f208900de02f80db010201c400380150736001402e808d01d203b401b8ee30f3a001402382c100060a3c00395ab074205b481e403780e2001c00a839b000a01741608003006e025c2b6903d015e3b8c822904723d654c40e3965703220c1c2f440ed800a001c03882c1000624cc3d1884510da40fc820904508b2001c65f8cbb12661e843e487a9111605d42ac80970ada40f4823873323d643ac0ca8f4927be474437384c9124a16348bb40e98a4e017a070c07d1fbd036e140800501b60384103842700bf017c070c169000a098c003828d283600fcb198ee281b70f740b4801a81a7001c6b6800480e3001416080708197001c81f40bb80063e2a038c00300e1025e00391c88103001c72f4079800e4112038c0071f31017e0038fde80370054810800780e2006c6238005000e017c03c80191221006e0038019000a006c02f80031f7d01c602f8005000e00640389127216d01c6038805f800a017ca1f800500be006c001807905aa020404b95eb1d09025e002801b000601e471e4081800a017c00d800305aa01e471b80cb1ca1017e002801b000603ac04095eb002a41ac00d8015000a000c075805f11d649ec779405f80360054002800301d6001c02f80972c4501fe0e18625112d01e600280bb0036000c00382d501b6034c03c8c4700fd036e00d80050006001c03c811681a7001c00d8079037d02ee03c8070812f11242ed40798136001400d800300f2025c16a80bb2bd6239205dc097000a006c00182d50176006c80140bb819601e205ac5330225025e00d801502b23fb2040c01500363fb203cc0050036000c1408f8a803700145f9801a80e306bc003402183124fda00dc015000e04b40028b6f00fa001c00d826300e2008409784232cf2245c919921708e20bdc00a937f01b63862010c005000e2dbc00d807100f2008403e80cb1c8101e60a0808080e30014131801b00422dbc03e800700f201c4a47946d013e3a42038c0050042006c03e807117520054739407980fa05045fc80551d21006e0028bf3000a01e400a8b6f000e0a3400d95e901d5006e0a0801a80f300145b78007012e098c05a946d013e01e205ac00504c6005401080070be60a3405a90790ca659e420c8ef5103a00fc55a40b5800a00540108ba920dd025e0028bf3000a001c0a08015004241ba03cc079012d00860028bf30041027e031841f082a042c8d585b7020e11249e691d907fa04e46a6802b2b510206131808080430084002807d0369020603e8049059e020415682a9079a04d45f792ae804300141318021002a1154422828d0fa258cc90e8bf51d79008600a85c7000a2dbc003801b8092098c167801b00420a4415682a9079a04d49578c1d0be60a3401f88bc81031954a18405b8caa0f6c3998575126901561318ba900920b3c05a82ad05523e3c09a92ae803719547c1400780360cf400a8006804f017405481c92296481cb3f82b6800f001c93d80270102016c02a405f8ac641b202dc005004e02040038ce10239009e013801b000e49ec02ac455108a1e8c3f58a0300a9015e15c966c80ab001400180eb12663b3a019c18f079e0b3cb12865f0aee4f24133890d1d71009e00d90710036001403e81f6803700148938007802a006c835801500aa005400d8027000a01f400188db01d6115c42287a3108651ac0038c0702aa302479c805b00be3fc2013c01b01c2009c0194055803641ca013c055013e015c002802701760014a338e8f079e196ca9340bb908a210c425886b0036015404f80571cda0f8400280270c160ee49b085f91812506405d85a50c5a033614882ce81772fe474c80bd1c65015e04f845503ae00064219101108a1fac3d185f9054209d417a80a1001600040068057050e313c0d3409f803603ac02a80bb002a2f9469581431c31015600d833d00360c2c00a801b03ed00ce19e801b8102027c02a8033013e006c04090b70102027c00d8fbf013e006c02a8005006e020420f80cd2af234acaf48ced01d10336002804904d601e41be4081a606001202ac005013e006c066805526063f2202ac00526060334002807d0102027c00d841f00c6041c86880551d26067422b81ef033e) (q (ReplayFast.packedGroup 6 0x5413180eb007e06a40678655103a001400a828d2b561e8488081bb052244245f9806c80b3001409e81390376476404f806d00b20fb40a480e5093e34bc25080eb27821022072c4d5000a06ec04d8107220603ac24780e480f7015c03d81af00e106ee07e809d813a06da0d2cfbf1be642fc0d290b6836f006408e409d813a06d61408006813b182c04e4171a7e61c0c0b841b18f6e0f7c95141af8be60a3419a409d81360272019c00304c62ea401941418282000a05ec2c10cfe02f20d5c003020106a62f9828d0e0646720d3c65504c63e0a0cfc18b24c90676314812a83371354047812b09220bfa0ccc7bd26f1061e3fa82ca830710e43038605253a100a0bfc6050475027e131809f28d9058e31382b902c628e20b0c17502c100360d08433269e003495d415b80320182081c2c1020504be2468d4c822305fc19140e388d2038a07dc1112ada44bc2c8403789264a5a013c037004e056c07d812e830301240319301083e10ec21b9291022210fa000c001214105f600082f282db0004176416380020d4a0b0c00114a5057e0008f9a82bb0004b50415b80022eca0acc0011a1505560008c5682a7000468b41518002340a0a4c0011eb905160008cd8827f000468f413d800233e209cc00119f904d60008c7882670004854412f8002379a096c00120c904960008fb482470004781411f80023ffa08ec0012129045e0008ff88227000484f410d80023402085c00121390426000909a820f000484841018002378a07fc001203d03f6000902e81f3000477e40f180023c1a077c001184903b60008ebe81d7000477d40e98002425a070c0011bd1036e0008f8881ab00047db40d380023eba067c0012131032e0008cf6817f000467d40bb80023d92059c00118a902be0008f5e812f00047ab40918002424a041c00120cd0206000906080f7000477840798002418a038c00120bd01b6000905c80d700047f5405f8002337202bc00120d1010e0008dde806f00046dd402780022eda00ec0011ced006eac388350f6e4f7200ac001211d001e0008ff6800b3eb4000c01d0036006402f800700da52e43d188450376001c02f806d004e0014021805d00ae108403888a1173a16d42d795150002007400d8019002a087c03580830c160ee425784a9275650148f382891a4e0e8c1ce84070652433c7b986570d3200dc89d407180be01ac00e808300360064036955d1e2101b6035801d012d00de36586fd0d1a4d4c01b406b81aa001e003801b00320074822405f800200141608003003a017a02bc01d00e1010e00e80788003006c00e801920160074000801b003202ca00ec527003900de26c86fa803b015c002801d00fa010c057803680af149c00e8005004e01ac210804300ae040402e8107006e0104b4f8563003601f4046860b07723cf4806871901223b4c0ba951c80d7010c02b806b033621b2035c015000a0f9c00e40578a4e010c00a8037000a007403e808d004e006c30583b9200a3fb465184cf08422e74a8a85af09521ddc035823500ae4032035c16702ea4dc47694057800a009c135801b0cae1b2c2f54043800a007403e80030a4e3e2a01bc527000e0014070801d806e00740028027040e0054013800100360064725823700ae0ec432b8e74803b00740678026806f00740368027000a1fb401385c7000e0014075811b00d5009e021807b006e009c00d8019000a01f405d80410106402c5808458804f01ec040800500fa009a05dc0050006017a059c93900090206021807080f7010c03cc001038a006a01bc043006d01b6002800300d9009e0468005008e000c00d801900f2009c1b9406d800238f2021c52700da010c03d8081015f010447d408181aa01ee0038fdf008701b4000800500fa01ec1dd804308ae211441280412a8654740a2847101e101ee00d9445008501b6002806d017501e60028047011a006c30583b9003202fc1b9406d8002001403e804300da38f4002801b000201f413180d3015e3a1470e95551d1d01b6002800100fa38f4002801b000201f413180af1d1e0104b1e818f0e4a3a1c3c9929a8087001403e801d8102000600e96eb0002006c00c8043003a292485c80d50039010e021801b00320004002801d00da000c7ca406d800a018c000801b0032035403c801b000200640364079abe23f02021c01b0032000419e401d803601e4000c2d1000a000402183b68003010c000804108aa527442284710f4652640b3807b05a211c4003801d257101ee3d1949902ce47fc00d4001808603a400080db00f602cc06540e98136006c00c80071289036e00d844d0136010c00081d70032001c06d894505ca1154093884301661c648808167014645e40e540db8036113404d804300020064003894505ca049c38c8455108602cc880816702ea028c8bc819d1dcd010e04d80db0b8e046c02140db8086026c08d80db0086010400d800504c600040eb801908aa292492288451096059c0ba882510d622c490e82230332084c56e814b146a196cb198f1d02a203f478a40db80860356a22801a80870004021807b01960a84059407b83ae006c30583b9000e00140bc8f2d03f6330c03d40cb8002001c493903c8167211442187a32202454404940438086115400d884510861fac88085f90542028400582870e4a064442c40438002) (ReplayFast.packedGroup 6 0x360218011003203a4008800d01fa4c0c9b0806d00360242008c00d007e009c3138011023a03f40218029019e04e42f782c10cfe189c062802f002a0d140c0803300da22441f081ff283212f40a480bd020d00ce09c82c10cfe189c0628091030201b40669384805f0f6c224818f0aee4f2494a826707e61c741068ba92b6a134ca34877e805317bc1468335002a189c04d8032804f047401480e8801b00340214013a9321e943de803f08f65bb406c400d8006004c1318139045a0474160867f07de143c013844d00821094031928102320a84458802f043243fc1e285f905b20ea4a5a814922e60034238808b020d0106160867f221a021492a82d90e4a511a013c01502f60fbc0628001007e4bf441487bf1aa9004e04e80e88023000c01380e0801f0074074800f0026010408e80550022001202ac5ef027a04e40a7818f020e08b407e828d00aa01b493d83e101d60cdc0a484d5035a03ea02ac14f020e04f48919415118e05240ca927301d60c0c098848f2a050106009813d027252ac009800f01d2010403e834b00da491c3928043000a00e407e842f1c0a55e43cd8ced01d605f40ba9367126601dc00487a504921ef49dc82228083004c007807d008604f40748d190122053c1e78725031e041c1c282e70602033c89186c100d9004e00780e90026001402080110239010600780e900260d2c0368005002a01f4021817928aa1e9436c87bd008203f402a842f02ee016a02ad679047a125c000813702fa2a7a020c0432b9e061423880eb02fa035a009c00f002a01f402180e90072015408e8041002601b41f081f303b602440bd967901d5004e11680fd009e0a3403e8043007204f4891941504c20c040a482210426004a02ac015001e01f4021813d01d2346404880410fce02940364041897a130408393210291004e0b984c125f61ea43d087ef28024f94af6806c801f001c07480410c16032407e8013001e015400280591752024447a88912cb6449c03640558892001c14785ef000615cc0218039233a1bf40c78812801f010430580c901fa013c003828f01d2023400a8055000a05e4ad587a90f4a1fdc43587ef0f7a003c02e82970e520b2c1098249006a038caab8423083e0244b2d806c801f001430580c901fa013c0038043052e1ca4165800f0426092411382f7060e0a640754055802a182c0648007051e17bc0eb8003008600e4936919d0f521c14381888b0fee1fbc9e182970e5208dca4895a7228e085c1c48e528027010430580c901fa001c074810700aa0014009801500b22ea433081030e8e1cac2b2825880b3013c021926d0f4a1b643de927b2a1e03ac0be847102ea035a009c00700aa001408380410c16032407e828f102e0bf400980dd08e2010cab2866080ab03a408380410c160324003828f0006010c93687a90f42222c43587ef105a0a5c3948955228e2c44005852f081203da009c00701d2004c0834041800e023409e813901d2047402080552b9e0a244ac801500b20014ad5807526064d8403693b3012101d609c813d000e0a2404695cf12b2005402c80052b561ea43f791210016010c98c814301d501660038003008600e414488f52a9a1e6c3d487ef2242002c10980750492317a02ac041023a001c09e8139020e016400295cf08e20a2417e805480b3041c020811d000e04f409c80e90006010cae7801300ab0054a1b963080270a2401c84bd2692553400992fe8083047400380e901fa0164002809f00aa010447a87f505120a5c16683b11776033a020c047051203a400280fd008255343d487ef2242084c00787a50f7a00540bc80bf000203ac06c82f7045102fe023805d051203a48908213001e031c0a495db1205015607480070512001407e80412a9a1ea43f7949106ae36440a4816b13ca01540c8813702fa276202ac00702920154074409f800e016400280fd008203a408380bf013e030404888f5052e0a24aa68bb10fea0b2c3d285cb104e0d72060c047008209ac144954d0f521fbc89082130449027e00380fd01d2010c002804107be0a24aa693490f52131c3f78149292244841ab800b1e66027a05fc10701fa08bc00a405981fa047400380e90006010c02c8107017e01041ef82892a9a4d243d484c70fde05247b09490817f03f41ef80e9023a016408380030086001c00a84bd26910166b1e80e900b2001a02dc0eb2af233b202cc0fd00820a24aa687a90fde52441ab80552612052202ac28901fa0104aa687a90fde4484109801502e633b4000872e805706dc014c1b5051a00a402a80590086005401c91e10f52222c015810722ee06a437e83d7019d00ae14691e10f521fbc44587a1019602fc2f991770e021c14072402980aa06ec160867f00b2013c021828d0be647843d487a10fde016c08385732a1e238401580290451016e41691010086014c09c81bb23b211249389505032a0524b73808f09aa52d41ab80c1050a501c009806d100e14c4204405580b206ec0a08bf300da0f8402a80150346041c02d80cf035e05c407584c1289a05220d1c01507c212f40b881a7019d015609c82c10cfe0152072d1010072014c945850924e2004c1f283e3034619bc1424059836a016402180e5002a0a3401c81a9019e195451640e58086014c0dd927b0086001404fd31901d50166146805911ce))) (q (ReplayFast.packedGroup 6 0xb60db8000803b007c0c98041001e46cc009400f8026003c0c49212801f004c00f84db00fe006402081c323be0bc405682910566003400e800f118e10b4512400f8026003406480fd00de0124007800b08ca049406980db2156126407683092532442c016401d80260064020801f038602b426d807f019203f48ef82f11252043c292816700a6007400986cf25ba4eda029c013003e01040e184db00fe006406480fd1252043c292816506e2014c87585810ca20da43be40538026007c26d807f0082006406480fd1252043c29281670e660072020c0130002070c913403f82520f0201ec08906c90096144829711ea061a00fc0130002014ca218023003e0094afc803e804b510c03280690372471c8f6805a803f4d6c029803d003e010c21b92632402112ca26944300ca505c006802529260cc411580390081009601e801f0896505c006935b008610dc93192010872510c032806700d2005c0118127014e0094195926b033d007e9ad9443002e014c01e8019003e498ca0b800d011a04ac9008043289a00e40c180418166344c086813f02e60162012c67f028a4c5c0ac401fa6b6110400f803d2886009400b8139027a100c1ff929d0082162a02dc575285101662f996e080ab00e48f087a90f4a1fdc36c82cd237601ca029d417011a11e406480fd1302510c0328069089246c40454045802a05cc0a440418b6e16b4216403f9656007606781b7002a1c0c00e403da82e006406480fc805f033c38181b6803b0a3487c917680070074001402b83560074080402980de04da010c3ab0879007603e80128017010c009808d003a0084000801903ba057c07e802b001604e4019400b81d6005400c802903ae058400587a722721ea43f7801d005611c408e8c69051e00741a6801300ba1b1c00c81dd01fa01240af810709b6070c03f8f0108ca0a4424c86ad005900ae00e8471027200f400a80eb0292528426084f7007e00aa005c02f2942002a01ec0130032077407e802902be023400e8f4701d606dc0838149051e1f72019c12f08921814175402d8be60a0c9f383570426518c09d40218086004c03e802100020064006c28900190086021801300fa00b401985590086004c00e847100fa123c0008015000e20bc0db81792b56205cab487a90f4e033c0a487ef22721ccc26084ff0dfa004cab4814900ba007424780012a6204e40db80150926122c04680450dd6008405880df016e240cb2b819528da02d2019c0010086004c02e808d008a1bac00e847100fa00640ee80fd091e122c24980412a6255a4029830700aa045c08980af297a05ac3d4888b0fde00f400f929d2db62f44019403d803a123c009805d011a011437583f723ae00f404380e70bd100f6009807d022e092412b803d0c1d015600e80130032077407e849300ba023402286eb091611c424780532a6205e4ad5922d0f521e9c26087ef227202ec28086fd004202dcb2b80e280a705440aa84c124590106021801d08e2004c00c81dd01fa123c00a82fd020d00ee32982af048e099416d83cb077e183a01bcfd100bd00ce37591770dfa038c010402f813256ac01f80f8805b053407e402ba98e1e940f0819880435b6c01a868d0426235c08a401d8026003c000801903ba03f2007c0130002007409c8049002625fc0109657044a08645dc832a800300040074029802601f400340218002003c0108027a5ba004a010d507002601f4001857b000e001441781b7051628aa00ec2b323e1006e38e95fd174a073a009c001003900460008019001d002e1478112801303cc45780f48003002c0098043007200040758027013600240a492ed0f5e1e8c627801524f603f4128811a8013004c004800101d651340028043027204f4008802725da1ebc3d19455002a11340cd40138016000447380ea801b0a3408f400b804e0b4400340098086009c01480270012002c313800d01fa112c93d8107027a04e494b80210916023ca9180cf19be15e410e9646801b003400480fc801b002c01b804d0072014c93d8597266e041c09c8015004210b4163808f01724a7c002811114aa103c4ab4009804e0b44013800d0026002400d900280270b44802400d8012009c00680130056094409090bc805742cc0168f6c802700241ef8053004e004c00d93fd1ed5008601c8015294a0522009c00d0012009c009801b8bf206c4976401384a2048485a400d801a08b408e400d804e002444681a48013041c01382d1001206540d0800b23d20522005c00101d5002600080eb24e21ebc04d8009000a53341c581488013001c1168ec7023900060068005003603f449987a1220200ac0748175018a026c0058015092e00040b192ed0542010c050800904c6004a005c00d000a24cc3d091010f521fbc01580e9054217e405080a3001606540cb828702920d5c010401b802200bc0219361012200ac0749303003601b2017c00d005e1ec436c92a5000900be01592ed01d1004608e802b111a03a2006c027001a00bc09c813d0022009c44694ab02390046008803b0066001a01dc2d1004d00ce0f880fc805f0054a1994a0802300ac07482a1004e0044014c88d0239009e01580e88023009c00692110f5e1e8ca508015001a004433f80fd027252aa013c019001a024401d80e8802300fc908911f0f5e1e8c412943d2931) (q (ReplayFast.packedGroup 6 0x1e004800503ae000c0058029006615ec41789de800b001c002801f001a000405a80ce801b00240028001003202e400681130216004403980710062012c02a40118012009c00f8109032a014493980ae801b0004002800d009600ac02a819500a2008405c9273029100360038005000202e400f801901660194006803d012200c4036400d808200148f087a10f920084048803f0522021404d8195258a0522003c009002a00b40038703035e0a3c40b80250be602ea004c00d0012000c014801100b22762008c033000900360088037000200340208012801b004c0278077002e4764224801f011200343ba8099015a100a006c089001a00bc31e923900e9005e03d80138012000409e81390156015c7584009808e004401b8043009601dc00480110892001c0158403091a004c032805f0aee2434034805500a602a4024863500ea141c282801703f2016cac9401782a6006c0118154802730bc004804d0892100c2468487003e010c008802b0006012c03b80b30e8e000403f805500a6005c0ca80490076030c05180350c8216242f692030072004c0aa816f07c24b82021c011006e010c758405b81420f640434059800e0a2c016403d8ca204cc01e812c80af01bc21640438846010a026c41f0085011e02380428097015c021403fa28e001a01ed317000d00e6001816c8067000c0ae4031abae001a015c01f005500be02094e2804f000c07c4025800603b2010c00301d5006e00180ee801b010420d4003804e01b4008808b01fa000c05280008007009c0368011000601ec148800d000e451c04840038006002600580048007004404580fd0002009c009804d00060274012818b005e017402d926b00120fdc00d84770041006e01380130006013404e801b000200bc02d805d24d6062c004848b004a0fdc2499203003e02c405b803f11ed00be03d8002804b0134001809d0002007c0138013012601ec3ba805d00f9000e008800d0006010c01c802700f20164096824d2a9a450c26887a90f4a0ebc37e87ef0db2062c18391d31c1e0dfa00dc0270026006c33f927b00c6022c0128033003e0634017953d092201aa017c063011601940f2809e804b006c93d80630116009c01e80588037006c005806f005e4fb400d800b004e00bc03c824d01fe022c00c8025010500be00d800b00de00c4017403d801601bc018c01924f610bc046401b8036009c018801f0006019c0408043012e131c216896901fe0f7c04580192692020a00dd27b007a10bc01b844d003500f60018004805f022c93d80fc804f00f493d8001000e00bc002800b007202e404a87a90fde006404580fd262e0064025802d027a04e400a8091102e033c0c180610ca2009c8fc80a70522023c11590e127cd02e600c800c805f00bc0018043003e0004016800700320184aeb8090805f02e400f83e1000200b40038015020e00bc13940bb80060ef402140b9a4f600f60008019006f022c07e402192fa00f2009c0370025005e4be8020801b005c0064061802e018205bc97d033902d600b815a8167005c06e40a7814e004a058c29d002502b64be812e815725f46d840a9802e10d2052c9290025028e4be823e81431f0c009409f802e403204ec7d70025026e9948012813325f4b6d4093aa2a004a047d3b70025023600b96c90025022e0098017019102267e88012810f28fc0094085a3ce004a03fcb8b002501f64be8c7a80f7522c009407792fa1baa03ac97d291901ce463801280d7005c06840698156004a033c8210025019600b8126800f005c0034063802e3f7a02fc0170cc10176159801280b70ac40094059802e01aa02bc05d002500d64be803480ab02a40094053a296004a028c1ad002501260d98012808301a4009403b8d02181ca6d4033802e3e2a011c013051e49cc0ca91e5015202b402180510522015200dc01312fa54545ce948b118e0d3c0824017802e006c00f810680370004009801b006e005c160867f055e01b408391e7089e2f0c9d5401b80360524009802d02d203f42028017058219fc03e804300720004083800502720abc0b580930f4e44e42fe801504da033c32a8871239a0f4401d817f05b5005e009802d00fa010c01c8033098e005c01183e1000a05ac0ed402380a601b200bc001002600cc160867f005a49e49138023002e06541469273027203aca048131033d00ce0a4801b8026000443e800100a6006c0208049006501060098019058219fc03e8135117e17f407e4033802625f400d80530002006403e804300720104160867f00ae016407781231a2a03f4268844900662dc202cc019008624cca1387a5025a209c89f947d01f9015e009807d008601047cf80788037004c0298001003201f4021801b00b2016c02b805f0072509c07c81a90245017e03d812c80af015ca1380f080b7035406980ed035e049202cc01300a6010400d807d2ad215f40f38ad080a7004cac28000809349ec02c404180020b84009401b8026006c0008655055e0064029804100fa010c08e8107000a00540a384bd007251540bc81690f4203f443186fd07a21de42f995d500da24a48f3814b02ad006e000897d00260164224807d00a60b0433f8655055e167c01980490bfa004c03491e70d8e006a02cc0fd02d200b2029c013035a489c000404980260c5419081bd2331) (ReplayFast.packedGroup 0 0x120014005800303ae00040198029000e0074007804513ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36387 : (runProg 6 (evenMask 217) (s36387,get4 s36387 0) p36387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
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
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s36387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R Z7665 u104 104),(R u1 Z3 1)⟩,⟨Z816,(R (R Z4767 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1762 u114 114),Z6164,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u101 Z2732 101),Z6873,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z188 u72 72),Z3789,Z7787,(R Z188 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2140 u44 44),Z6325,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2939 121),(R Z7150 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4024 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 (R u82 Z1344 82) 94),(R (R Z5439 u56 56) u86 86),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨(R Z2355 u38 38),(R Z6606 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3166,(R Z7268 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R u94 Z700 94),Z4550,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5857 u56 56) u114 114),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6759,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3314,Z7395,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z7734 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R (R u82 Z930 82) u86 86),(R (R (R Z4800 u8 8) u72 72) u86 86),(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨Z1854,(R Z6202 u104 104),Z1854,Z1854⟩,⟨(R Z2803 u86 86),Z7048,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3837,(R Z7806 u104 104),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1164 21),Z4988,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2170,(R (R Z6467 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2956 57),Z7171,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z579,Z4180,Z579,Z579⟩,⟨(R u91 Z1388 91),(R (R Z5490 u56 56) u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,(R (R Z6629 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u94 Z3202 94),Z7284,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z739,(R Z4658 u56 56),Z739,Z739⟩,⟨(R u91 Z1586 91),Z5965,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z6778,Z2594,Z2594⟩,⟨Z3372,Z7450,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3670,(R (R Z7750 u44 44) u108 108),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z979 91),(R (R Z4827 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),Z6232,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u103 103),Z7078,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u65 Z450 65),Z3877,(R (R Z7825 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1201,Z5175,Z1201,Z1201⟩,⟨(R u37 Z2285 37),(R (R Z6544 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,(R (R Z7195 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z618,(R Z4300 u56 56),Z618,Z618⟩,⟨(R u91 Z1421 91),(R Z5732 u114 114),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z6654,Z2414,Z2414⟩,⟨Z3260,Z7338,Z3260,Z3260⟩⟩,⟨⟨Z764,Z4708,Z764,Z764⟩,⟨(R u94 Z1635 94),Z6008,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2644,Z6824,Z2644,Z2644⟩,⟨Z3432,(R (R Z7472 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R Z7771 u104 104),(R u65 Z117 65)⟩,⟨(R u82 Z1026 82),(R (R Z4856 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u57 Z2076 57),Z6274,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2908 u104 104),Z7131,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z491,(R (R (R Z3992 u8 8) u72 72) u86 86),Z7848,Z491⟩,⟨(R Z1252 u72 72),(R Z5377 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2325,(R (R Z6576 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u57 Z3111 57),(R Z7249 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z668,Z4416,Z668,Z668⟩,⟨(R u94 Z1477 94),(R (R Z5778 u36 36) u114 114),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2443,Z6736,Z2443,Z2443⟩,⟨Z3293,(R Z7372 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z784,(R (R (R Z4747 u8 8) u56 56) u72 72),Z784,Z784⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6130,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2694 u114 114),(R Z6857 u104 104),(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3509,Z7646,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R (R Z7670 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R Z825 u72 72),(R (R Z4777 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6173,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R Z2748 u85 85),Z6879,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z192 u72 72),Z3813,Z7793,(R Z192 u72 72)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R (R (R Z4889 u8 8) u72 72) u114 114),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z2150,Z6337,Z2150,Z2150⟩,⟨(R u121 Z2943 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z5457 u86 86),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨Z2366,(R Z6613 u104 104),Z2366,Z2366⟩,⟨(R Z3181 u30 30),(R (R Z7272 u44 44) u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4568 u36 36) u114 114),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1554 27),Z5890,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2532 121),Z6763,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3319,(R Z7426 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,Z7738,(R u65 Z28 65)⟩,⟨(R (R (R u82 Z934 82) u86 86) u114 114),(R (R (R Z4805 u8 8) u72 72) u86 86),(R (R (R u82 Z934 82) u86 86) u114 114),(R (R (R u82 Z934 82) u86 86) u114 114)⟩,⟨(R Z1867 u104 104),(R (R Z6206 u44 44) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2824,Z7056,Z2824,Z2824⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3854,(R Z7812 u104 104),(R (R Z348 u72 72) u103 103)⟩,⟨Z1181,(R Z5082 u114 114),Z1181,Z1181⟩,⟨Z2207,Z6472,Z2207,Z2207⟩,⟨(R u121 Z2978 121),Z7179,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z592,Z4226,Z592,Z592⟩,⟨(R u91 Z1392 91),(R Z5506 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,(R (R Z6636 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3211,Z7290,Z3211,Z3211⟩⟩,⟨⟨Z749,Z4663,Z749,Z749⟩,⟨(R u91 Z1596 91),Z5982,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2616,(R Z6785 u104 104),Z2616,Z2616⟩,⟨Z3378,Z7457,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,Z7754,(R u65 Z65 65)⟩,⟨Z989,(R (R Z4838 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1936 101),Z6248,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2858 u103 103),Z7108,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z463,Z3882,(R (R Z7829 u44 44) u108 108),Z463⟩,⟨Z1212,(R Z5180 u114 114),Z1212,Z1212⟩,⟨(R u37 Z2294 37),Z6558,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3076 u44 44),Z7199,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z628,(R Z4314 u86 86),Z628,Z628⟩,⟨(R u91 Z1425 91),Z5737,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2421,Z6668,Z2421,Z2421⟩,⟨Z3265,(R (R Z7355 u44 44) u108 108),Z3265,Z3265⟩⟩,⟨⟨Z770,(R Z4720 u56 56),Z770,Z770⟩,⟨Z1642,Z6014,Z1642,Z1642⟩,⟨Z2649,(R (R Z6841 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3441,Z7476,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3754,(R Z7775 u104 104),(R u65 Z127 65)⟩,⟨(R u82 Z1030 82),(R (R (R (R Z4862 u8 8) u36 36) u72 72) u114 114),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u121 Z2100 121),Z6285,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),Z7135,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z499,(R (R Z4000 u8 8) u72 72),Z499,Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5399 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2333,Z6585,Z2333,Z2333⟩,⟨(R u121 Z3132 121),Z7253,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z672,Z4470,Z672,Z672⟩,⟨(R u94 Z1529 94),(R (R Z5783 u36 36) u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2450,Z6742,Z2450,Z2450⟩,⟨Z3301,(R Z7376 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z793,(R (R Z4755 u8 8) u72 72),Z793,Z793⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6138 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2698,(R Z6861 u104 104),Z2698,Z2698⟩,⟨Z3517,Z7650,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,Z7674,(R u1 Z16 1)⟩,⟨(R Z829 u72 72),(R (R Z4783 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1811,Z6188,Z1811,Z1811⟩,⟨(R (R Z2776 u38 38) u56 56),Z7037,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u6 Z264 6),Z3820,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u6 Z264 6)⟩,⟨Z1148,(R (R Z4895 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2162,Z6454,Z2162,Z2162⟩,⟨(R u57 Z2948 57),Z7159,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4040 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z5463 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,(R Z6617 u104 104),Z2371,Z2371⟩,⟨(R u94 Z3193 94),(R (R Z7276 u44 44) u108 108),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4584 u36 36),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u27 Z1565 27),(R (R Z5927 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,Z6770,Z2547,Z2547⟩,⟨Z3327,Z7430,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7742 u104 104),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R (R (R Z4811 u8 8) u72 72) u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z6220,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R Z7061 u44 44) u108 108),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z406,Z3861,(R Z7817 u104 104),Z406⟩,⟨Z1193,(R Z5095 u86 86),Z1193,Z1193⟩,⟨(R Z2217 u108 108),Z6483,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7184,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z603,Z4244,Z603,Z603⟩,⟨(R u27 Z1397 27),(R Z5621 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2395,(R (R Z6643 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3239,(R (R Z7300 u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨Z754,Z4672,Z754,Z754⟩,⟨Z1626,Z5994,Z1626,Z1626⟩,⟨Z2626,Z6789,Z2626,Z2626⟩,⟨Z3385,(R Z7463 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z7758,Z88⟩,⟨(R Z1013 u18 18),(R (R Z4846 u8 8) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z6260,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨Z2890,Z7112,Z2890,Z2890⟩⟩,⟨⟨Z475,(R (R Z3976 u8 8) u72 72),Z7834,Z475⟩,⟨Z1232,(R (R Z5317 u36 36) u86 86),Z1232,Z1232⟩,⟨(R u101 Z2307 101),Z6563,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3099 u108 108),(R Z7230 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4358 u86 86),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),(R (R Z5770 u36 36) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2430 u103 103),Z6688,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3271,Z7359,Z3271,Z3271⟩⟩,⟨⟨Z774,Z4728,Z774,Z774⟩,⟨(R u94 Z1647 94),Z6022,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6846,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3456,Z7482,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R (R Z7779 u44 44) u108 108),(R Z162 u8 8)⟩,⟨Z1034,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1034,Z1034⟩,⟨Z2117,Z6304,Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z7140,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z506,(R (R Z4008 u8 8) u72 72),Z506,Z506⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5408 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,Z6596,Z2341,Z2341⟩,⟨(R u121 Z3142 121),(R Z7257 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z678,Z4506,Z678,Z678⟩,⟨(R u94 Z1536 94),Z5846,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2464,Z6746,Z2464,Z2464⟩,⟨Z3305,(R (R Z7380 u44 44) u108 108),Z3305,Z3305⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4759 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6145,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2708 37),(R (R Z6865 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3525,Z7655,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7678,(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z4793 u8 8) u72 72) u114 114),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1815,Z6196,Z1815,Z1815⟩,⟨Z2793,Z7044,Z2793,Z2793⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3825,(R (R (R Z7802 u44 44) u104 104) u108 108),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1154,(R (R Z4901 u8 8) u72 72),Z1154,Z1154⟩,⟨(R Z2166 u108 108),(R Z6461 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2952 57),Z7163,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z565,(R (R Z4048 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1383 91),(R (R Z5470 u36 36) u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2378,(R Z6621 u104 104),Z2378,Z2378⟩,⟨Z3198,Z7280,Z3198,Z3198⟩⟩,⟨⟨Z728,(R Z4636 u56 56),Z728,Z728⟩,⟨(R u27 Z1572 27),Z5960,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2563 u18 18),Z6774,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3351,(R (R Z7446 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3663,(R Z7746 u104 104),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z970 91),(R (R Z4817 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),Z6224,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,Z7072,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R (R Z7821 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R Z1197 u85 85),(R Z5123 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2222,(R Z6538 u104 104),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7190,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4260,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1401 27),(R (R Z5711 u36 36) u114 114),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2406 u39 39),(R (R Z6647 u44 44) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3251,Z7334,Z3251,Z3251⟩⟩,⟨⟨Z759,(R Z4688 u114 114),Z759,Z759⟩,⟨(R Z1630 u30 30),(R (R Z6001 u44 44) u108 108),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2633,Z6819,Z2633,Z2633⟩,⟨Z3401,(R (R Z7468 u44 44) u108 108),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,Z7765,(R u1 Z101 1)⟩,⟨(R u82 Z1019 82),(R (R Z4851 u8 8) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6265 u44 44) u108 108),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2898,Z7116,Z2898,Z2898⟩⟩,⟨⟨Z484,(R (R Z3984 u8 8) u72 72),Z7838,Z484⟩,⟨(R (R Z1248 u72 72) u86 86),Z5366,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u101 Z2316 101),(R Z6570 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3103 u108 108),Z7234,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z648,Z4404,Z648,Z648⟩,⟨(R u21 Z1461 21),(R (R Z5774 u36 36) u114 114),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2435,Z6697,Z2435,Z2435⟩,⟨Z3280,(R (R Z7363 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z778,(R (R (R Z4736 u8 8) u72 72) u86 86),Z778,Z778⟩,⟨Z1651,Z6104,Z1651,Z1651⟩,⟨Z2690,Z6851,Z2690,Z2690⟩,⟨Z3470,Z7488,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3783,Z7783,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1044 21),(R (R Z4876 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2134,(R Z6320 u104 104),Z2134,Z2134⟩,⟨(R u121 Z2934 121),(R Z7146 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z510,(R (R Z4016 u8 8) u72 72),Z510,Z510⟩,⟨(R (R Z1328 u18 18) u30 30),(R (R Z5421 u36 36) u86 86),(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,⟨(R Z2350 u38 38),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3150 121),Z7264,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u6 Z686 6),(R Z4538 u56 56),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u94 Z1545 94),Z5850,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6754,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3310,Z7385,Z3310,Z3310⟩⟩,⟨⟨Z807,(R (R Z4763 u8 8) u72 72),Z807,Z807⟩,⟨Z1751,Z6156,Z1751,Z1751⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6869,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3563,(R Z7661 u104 104),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R (R Z7667 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z819,(R (R (R Z4769 u8 8) u72 72) u86 86),Z819,Z819⟩,⟨(R Z1763 u114 114),Z6166,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u101 Z2734 101),Z6875,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z189 u72 72),Z3799,Z7788,(R Z189 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4886 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2141 u44 44),Z6329,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2940 121),(R Z7151 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4026 u8 8) u72 72) u114 114),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1345 94),(R (R Z5444 u36 36) u86 86),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2356,(R Z6608 u104 104),Z2356,Z2356⟩,⟨Z3172,(R Z7269 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z701,(R Z4556 u36 36),Z701,Z701⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5863 u56 56),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u57 Z2490 57),Z6760,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3315,Z7397,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,Z7735,(R u65 Z25 65)⟩,⟨(R (R (R u82 Z931 82) u86 86) u114 114),(R (R (R Z4802 u8 8) u72 72) u86 86),(R (R (R u82 Z931 82) u86 86) u114 114),(R (R (R u82 Z931 82) u86 86) u114 114)⟩,⟨Z1860,(R Z6203 u104 104),Z1860,Z1860⟩,⟨(R (R Z2804 u86 86) u114 114),Z7049,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3839,(R Z7807 u104 104),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1167,(R Z5019 u36 36),Z1167,Z1167⟩,⟨(R Z2193 u44 44),(R (R Z6468 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),Z7173,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4184,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1389 91),(R Z5491 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2383,(R (R Z6630 u44 44) u108 108),Z2383,Z2383⟩,⟨(R u94 Z3203 94),Z7285,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z744,(R Z4659 u56 56),Z744,Z744⟩,⟨(R u91 Z1590 91),Z5966,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2597,Z6781,Z2597,Z2597⟩,⟨Z3373,Z7451,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R (R Z7751 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u91 Z980 91),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1902 101),Z6233,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2855 u103 103),Z7079,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z455,Z3879,(R (R Z7826 u44 44) u108 108),Z455⟩,⟨Z1202,Z5176,Z1202,Z1202⟩,⟨(R u37 Z2287 37),Z6548,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3073 u44 44),Z7196,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z621,Z4304,Z621,Z621⟩,⟨(R u91 Z1422 91),(R Z5734 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,Z6660,Z2415,Z2415⟩,⟨Z3262,Z7339,Z3262,Z3262⟩⟩,⟨⟨Z765,(R Z4710 u56 56),Z765,Z765⟩,⟨(R u94 Z1636 94),Z6009,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2645,Z6826,Z2645,Z2645⟩,⟨Z3433,(R (R Z7473 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R Z7772 u104 104),(R u65 Z118 65)⟩,⟨(R u82 Z1027 82),(R (R Z4857 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u57 Z2080 57),Z6276,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z2909 u104 104),Z7132,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z495,(R (R Z3994 u8 8) u72 72),Z7850,Z495⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5378 u36 36) u56 56),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2329,Z6580,Z2329,Z2329⟩,⟨(R u57 Z3112 57),(R (R Z7250 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z669,(R Z4432 u36 36),Z669,Z669⟩,⟨(R u94 Z1483 94),(R (R Z5779 u36 36) u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2444,Z6738,Z2444,Z2444⟩,⟨Z3294,(R Z7373 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z787,(R (R Z4751 u8 8) u72 72),Z787,Z787⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6134,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2695 u114 114),(R Z6858 u104 104),(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3510,Z7647,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R (R Z7671 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z826,(R (R (R Z4778 u8 8) u72 72) u114 114),Z826,Z826⟩,⟨(R (R Z1788 u36 36) u39 39),Z6176,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2753,Z6881,Z2753,Z2753⟩⟩,⟨⟨(R Z193 u72 72),Z3816,Z7794,(R Z193 u72 72)⟩,⟨(R u21 Z1099 21),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u114 114),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2152,Z6338,Z2152,Z2152⟩,⟨(R u121 Z2944 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1352 94),(R (R Z5460 u56 56) u86 86),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2367,(R Z6614 u104 104),Z2367,Z2367⟩,⟨Z3186,(R (R Z7273 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u94 Z709 94),(R Z4572 u36 36),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1558 27),Z5918,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2537 u114 114),Z6764,(R Z2537 u114 114),(R Z2537 u114 114)⟩,⟨Z3321,(R (R Z7427 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z7739,(R u65 Z29 65)⟩,⟨(R (R (R u82 Z935 82) u86 86) u114 114),(R (R (R Z4806 u8 8) u72 72) u86 86),(R (R (R u82 Z935 82) u86 86) u114 114),(R (R (R u82 Z935 82) u86 86) u114 114)⟩,⟨(R Z1868 u108 108),(R (R Z6208 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2827 u39 39) u56 56),Z7058,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3858,(R Z7813 u104 104),(R (R Z349 u72 72) u103 103)⟩,⟨Z1182,Z5083,Z1182,Z1182⟩,⟨Z2209,Z6473,Z2209,Z2209⟩,⟨(R u121 Z2979 121),(R Z7180 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z593,(R Z4238 u56 56),Z593,Z593⟩,⟨(R u91 Z1393 91),(R Z5507 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,(R (R Z6640 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3219,Z7291,Z3219,Z3219⟩⟩,⟨⟨Z751,Z4664,Z751,Z751⟩,⟨(R u91 Z1597 91),Z5984,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2618,(R (R Z6786 u44 44) u108 108),Z2618,Z2618⟩,⟨Z3380,Z7460,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3694,Z7755,(R u82 (R u65 Z69 65) 82)⟩,⟨Z995,(R (R (R Z4839 u8 8) u36 36) u72 72),Z995,Z995⟩,⟨(R u101 Z1937 101),Z6254,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2886,Z7109,Z2886,Z2886⟩⟩,⟨⟨Z466,Z3883,(R (R Z7830 u44 44) u108 108),Z466⟩,⟨(R (R Z1224 u8 8) u56 56),Z5184,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2296 37),Z6560,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3089,Z7200,Z3089,Z3089⟩⟩,⟨⟨Z631,(R Z4326 u86 86),Z631,Z631⟩,⟨(R u91 Z1426 91),Z5750,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2424,Z6669,Z2424,Z2424⟩,⟨Z3267,Z7356,Z3267,Z3267⟩⟩,⟨⟨Z771,Z4722,Z771,Z771⟩,⟨(R u94 Z1643 94),Z6016,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2651,Z6842,Z2651,Z2651⟩,⟨Z3443,Z7477,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R (R Z7776 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u82 Z1031 82),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u121 Z2102 121),Z6290,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2917 57),(R Z7137 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z500,(R (R Z4002 u8 8) u72 72),Z500,Z500⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5400,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2335,Z6588,Z2335,Z2335⟩,⟨(R u121 Z3136 121),Z7254,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u6 Z673 6),(R Z4476 u36 36),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u94 Z1530 94),Z5799,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2451,Z6743,Z2451,Z2451⟩,⟨Z3302,(R (R Z7377 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z796,(R (R Z4756 u8 8) u72 72),Z796,Z796⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6141 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2699 u114 114),(R Z6862 u104 104),(R Z2699 u114 114),(R Z2699 u114 114)⟩,⟨Z3519,(R Z7652 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,Z7675,(R u1 Z17 1)⟩,⟨Z830,(R (R Z4787 u8 8) u72 72),Z830,Z830⟩,⟨(R Z1812 u103 103),Z6193,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7038,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3821,(R (R (R Z7799 u44 44) u104 104) u108 108),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1150 21),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2163,Z6456,Z2163,Z2163⟩,⟨(R u57 Z2949 57),Z7160,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4042 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R (R Z5466 u36 36) u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,(R Z6618 u104 104),Z2374,Z2374⟩,⟨(R u94 Z3194 94),(R (R Z7277 u44 44) u108 108),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4588 u36 36),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u27 Z1566 27),Z5938,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2552,(R Z6771 u104 104),Z2552,Z2552⟩,⟨Z3337,Z7431,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R Z7743 u104 104),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4812 u8 8) u72 72) u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6221,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2834,Z7064,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R (R Z7818 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1194,(R (R Z5098 u56 56) u86 86),Z1194,Z1194⟩,⟨(R Z2219 u108 108),Z6486,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7185,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z605,Z4246,Z605,Z605⟩,⟨(R u27 Z1398 27),(R Z5667 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,(R (R Z6644 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3245,Z7301,Z3245,Z3245⟩⟩,⟨⟨Z755,(R Z4676 u114 114),Z755,Z755⟩,⟨(R Z1627 u30 30),(R Z5997 u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2627,Z6790,Z2627,Z2627⟩,⟨Z3386,(R Z7464 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,Z7760,(R u1 Z89 1)⟩,⟨Z1014,(R (R Z4847 u8 8) u72 72),Z1014,Z1014⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R Z6261 u104 104),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2892,Z7113,Z2892,Z2892⟩⟩,⟨⟨Z478,(R (R Z3978 u8 8) u72 72),Z7835,Z478⟩,⟨Z1234,(R Z5320 u86 86),Z1234,Z1234⟩,⟨(R u101 Z2310 101),Z6564,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3100,(R (R Z7231 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R Z642 u5 5),Z4372,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),(R Z5771 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2432 u103 103),Z6689,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3274,Z7360,Z3274,Z3274⟩⟩,⟨⟨Z775,Z4730,Z775,Z775⟩,⟨(R u94 Z1648 94),Z6024,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2679,Z6847,Z2679,Z2679⟩,⟨Z3460,Z7483,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3775,(R (R Z7780 u44 44) u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨Z1035,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1035,Z1035⟩,⟨Z2122,Z6310,Z2122,Z2122⟩,⟨(R u121 Z2931 121),Z7141,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z507,(R (R (R Z4010 u8 8) u36 36) u72 72),Z507,Z507⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5412 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,Z6598,Z2342,Z2342⟩,⟨(R u121 Z3143 121),(R (R Z7258 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4508,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u94 Z1538 94),(R Z5847 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2465,Z6748,Z2465,Z2465⟩,⟨Z3306,(R (R Z7381 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4760 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6146,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6866 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3545,Z7656,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7679,(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z4794 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1817 u103 103),Z6198,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2800 u114 114),(R Z7045 u104 104),(R Z2800 u114 114),(R Z2800 u114 114)⟩⟩,⟨⟨Z300,Z3830,(R Z7803 u104 104),Z300⟩,⟨Z1158,(R (R Z4902 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z2167 u108 108),(R Z6462 u104 104),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2953 57),Z7164,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z566,Z4080,Z566,Z566⟩,⟨(R u91 Z1384 91),(R (R Z5472 u36 36) u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2379,(R Z6622 u104 104),Z2379,Z2379⟩,⟨(R u94 Z3199 94),Z7281,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z729,Z4640,Z729,Z729⟩,⟨(R u91 Z1580 91),Z5961,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2564 u18 18),Z6775,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3352,Z7447,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R Z7747 u104 104),(R u1 Z37 1)⟩,⟨(R u91 Z971 91),(R (R Z4819 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),Z6225,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2841,(R Z7074 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R (R Z7822 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R Z1198 u85 85),Z5141,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2276,(R (R Z6541 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7192,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4272,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1402 27),(R Z5712 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2407 u39 39),(R (R Z6648 u44 44) u108 108),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3257,(R Z7335 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z760,(R Z4696 u56 56),Z760,Z760⟩,⟨Z1631,(R (R Z6002 u44 44) u108 108),Z1631,Z1631⟩,⟨Z2639,(R Z6821 u104 104),Z2639,Z2639⟩,⟨Z3403,(R (R Z7469 u44 44) u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,Z7766,(R u1 Z103 1)⟩,⟨Z1021,(R (R Z4852 u8 8) u72 72),Z1021,Z1021⟩,⟨Z2064,(R (R Z6266 u44 44) u108 108),Z2064,Z2064⟩,⟨Z2900,Z7128,Z2900,Z2900⟩⟩,⟨⟨Z485,(R (R Z3988 u8 8) u72 72),Z7839,Z485⟩,⟨(R Z1249 u86 86),Z5370,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u101 Z2317 101),(R Z6571 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,Z7235,Z3105,Z3105⟩⟩,⟨⟨Z660,(R Z4406 u56 56),Z660,Z660⟩,⟨(R u21 Z1467 21),(R (R (R Z5775 u36 36) u56 56) u114 114),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2437,Z6731,Z2437,Z2437⟩,⟨Z3283,Z7367,Z3283,Z3283⟩⟩,⟨⟨Z780,(R (R Z4740 u8 8) u72 72),Z780,Z780⟩,⟨Z1652,Z6112,Z1652,Z1652⟩,⟨Z2691,Z6852,Z2691,Z2691⟩,⟨Z3472,Z7643,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z182,Z3784,Z7784,Z182⟩,⟨(R u21 Z1046 21),(R (R Z4882 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2135,(R (R Z6321 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u121 Z2935 121),(R Z7147 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z511,(R (R Z4020 u8 8) u72 72),Z511,Z511⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z5422 u86 86),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R Z2351 u38 38),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3155,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u6 Z689 6),(R Z4540 u56 56),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5851,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6756 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3311,Z7386,Z3311,Z3311⟩⟩,⟨⟨Z809,(R (R (R Z4764 u8 8) u56 56) u72 72),Z809,Z809⟩,⟨(R Z1759 u114 114),Z6157,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6870,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3564,(R Z7662 u104 104),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R (R Z7668 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z822,(R (R Z4772 u8 8) u72 72),Z822,Z822⟩,⟨Z1765,Z6169,Z1765,Z1765⟩,⟨(R u101 Z2738 101),Z6877,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z190 u72 72),Z3810,Z7789,(R Z190 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4887 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2143 u44 44),Z6333,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2941 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4028 u8 8) u72 72) u114 114),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 Z1347 82),(R (R Z5450 u56 56) u86 86),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2361,(R Z6609 u104 104),Z2361,Z2361⟩,⟨Z3175,(R Z7270 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u94 Z703 94),(R Z4560 u36 36),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5874,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u121 Z2525 121),Z6761,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3316,Z7424,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,Z7736,(R u65 Z26 65)⟩,⟨(R (R (R u82 Z932 82) u86 86) u114 114),(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),(R (R (R u82 Z932 82) u86 86) u114 114),(R (R (R u82 Z932 82) u86 86) u114 114)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6204 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2805 u86 86) u114 114),Z7050,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3840,(R Z7809 u104 104),(R (R Z326 u5 5) u39 39)⟩,⟨Z1168,(R Z5063 u36 36),Z1168,Z1168⟩,⟨(R Z2194 u44 44),Z6469,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2975 121),Z7176,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4202,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1390 91),(R Z5492 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2385,(R (R Z6632 u44 44) u108 108),Z2385,Z2385⟩,⟨(R u94 Z3204 94),Z7287,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z745,(R Z4660 u56 56),Z745,Z745⟩,⟨(R u91 Z1591 91),Z5969,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,Z6783,Z2600,Z2600⟩,⟨Z3375,(R Z7453 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R (R Z7752 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),(R (R Z4831 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1903 101),Z6245,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2856 u103 103),Z7080,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z459,Z3880,(R (R Z7827 u44 44) u108 108),Z459⟩,⟨Z1203,Z5177,Z1203,Z1203⟩,⟨(R u37 Z2290 37),Z6550,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3074,Z7197,Z3074,Z3074⟩⟩,⟨⟨Z622,Z4308,Z622,Z622⟩,⟨(R u91 Z1423 91),Z5735,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,Z6664,Z2418,Z2418⟩,⟨Z3263,Z7340,Z3263,Z3263⟩⟩,⟨⟨Z766,(R Z4712 u56 56),Z766,Z766⟩,⟨Z1640,Z6010,Z1640,Z1640⟩,⟨Z2646,Z6839,Z2646,Z2646⟩,⟨Z3437,Z7474,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,(R Z7773 u104 104),(R u65 Z125 65)⟩,⟨(R u82 Z1028 82),(R (R Z4858 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u121 Z2093 121),Z6282,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2910 u104 104),Z7133,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z497,(R (R Z3996 u8 8) u72 72),Z497,Z497⟩,⟨Z1254,(R Z5379 u36 36),Z1254,Z1254⟩,⟨Z2330,Z6582,Z2330,Z2330⟩,⟨(R u57 Z3118 57),Z7251,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z670,(R Z4456 u56 56),Z670,Z670⟩,⟨(R Z1499 u85 85),(R Z5780 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2445,(R Z6740 u104 104),Z2445,Z2445⟩,⟨Z3295,(R Z7374 u104 104),Z3295,Z3295⟩⟩,⟨⟨Z789,(R (R (R Z4753 u8 8) u72 72) u86 86),Z789,Z789⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6136,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2696 u114 114),(R Z6859 u104 104),(R Z2696 u114 114),(R Z2696 u114 114)⟩,⟨Z3512,Z7648,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R (R Z7672 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R Z827 u72 72),(R (R Z4781 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1799,Z6185,Z1799,Z1799⟩,⟨Z2758,Z6882,Z2758,Z2758⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3817,Z7796,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R (R Z4891 u8 8) u72 72) u114 114),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z2160,Z6339,Z2160,Z2160⟩,⟨(R u121 Z2945 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),(R Z5461 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,(R Z6615 u104 104),Z2368,Z2368⟩,⟨(R u94 Z3188 94),(R (R Z7274 u44 44) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z710,(R (R Z4576 u36 36) u56 56),Z710,Z710⟩,⟨(R u27 Z1559 27),(R Z5922 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2542,Z6767,Z2542,Z2542⟩,⟨Z3322,Z7428,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7740,(R u65 Z30 65)⟩,⟨(R u27 Z938 27),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u86 86),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6209,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2829 u39 39) u56 56),Z7059,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3859,(R Z7814 u104 104),(R (R Z350 u72 72) u103 103)⟩,⟨Z1183,Z5085,Z1183,Z1183⟩,⟨Z2211,Z6478,Z2211,Z2211⟩,⟨(R u121 Z2982 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z596,(R Z4240 u56 56),Z596,Z596⟩,⟨Z1394,(R Z5508 u86 86),Z1394,Z1394⟩,⟨Z2392,(R (R Z6641 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3233,Z7298,Z3233,Z3233⟩⟩,⟨⟨Z752,Z4668,Z752,Z752⟩,⟨(R u91 Z1598 91),Z5990,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2621,Z6787,Z2621,Z2621⟩,⟨Z3382,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7756,(R u65 Z70 65)⟩,⟨Z1008,(R (R Z4842 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 Z1939 101),Z6256,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2887,(R Z7110 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z471,Z3886,(R (R Z7831 u44 44) u108 108),Z471⟩,⟨(R (R Z1225 u8 8) u56 56),Z5191,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2299,Z6561,Z2299,Z2299⟩,⟨Z3093,Z7228,Z3093,Z3093⟩⟩,⟨⟨Z634,(R Z4342 u86 86),Z634,Z634⟩,⟨(R u91 Z1427 91),Z5751,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z6670,Z2427,Z2427⟩,⟨Z3268,Z7357,Z3268,Z3268⟩⟩,⟨⟨Z772,Z4724,Z772,Z772⟩,⟨(R u94 Z1644 94),Z6018,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2656,Z6844,Z2656,Z2656⟩,⟨Z3446,Z7478,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3757,(R (R Z7777 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1032,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1032,Z1032⟩,⟨(R u121 Z2106 121),Z6301,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2923 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z501,(R (R Z4004 u8 8) u72 72),Z501,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5401,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2336,Z6590,Z2336,Z2336⟩,⟨(R u121 Z3137 121),Z7255,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z675,Z4502,Z675,Z675⟩,⟨(R u94 Z1532 94),Z5800,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2455,Z6744,Z2455,Z2455⟩,⟨Z3303,(R (R Z7378 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4757 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6142 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,(R (R Z6863 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3521,(R (R Z7653 u44 44) u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3596,Z7676,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1813 u103 103),Z6194,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7041,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3823,(R (R (R Z7800 u44 44) u104 104) u108 108),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1151 21),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2164 u108 108),Z6458,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2950 57),Z7161,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4044 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R (R Z5468 u36 36) u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,(R Z6619 u104 104),Z2376,Z2376⟩,⟨Z3195,Z7278,Z3195,Z3195⟩⟩,⟨⟨Z724,(R Z4608 u56 56),Z724,Z724⟩,⟨(R u27 Z1570 27),Z5946,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2553,(R (R Z6772 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3339,Z7432,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7744 u104 104),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),(R (R Z4814 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),Z6222,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2836,Z7065,Z2836,Z2836⟩⟩,⟨⟨Z429,Z3864,(R (R Z7819 u44 44) u108 108),Z429⟩,⟨(R Z1195 u85 85),(R Z5099 u86 86),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2220 u108 108),Z6488,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7186,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z608,Z4248,Z608,Z608⟩,⟨(R u27 Z1399 27),Z5673,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2403 u39 39),(R (R Z6645 u44 44) u108 108),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3246,Z7304,Z3246,Z3246⟩⟩,⟨⟨Z757,(R (R Z4680 u56 56) u114 114),Z757,Z757⟩,⟨(R Z1628 u30 30),(R Z5998 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2630,Z6791,Z2630,Z2630⟩,⟨Z3388,(R Z7465 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7761,(R u1 Z92 1)⟩,⟨(R u82 Z1016 82),(R (R Z4848 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R Z6262 u104 104),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨Z2894,Z7114,Z2894,Z2894⟩⟩,⟨⟨Z480,(R (R Z3980 u8 8) u72 72),Z7836,Z480⟩,⟨Z1236,Z5333,Z1236,Z1236⟩,⟨(R u101 Z2311 101),Z6566,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3101 u108 108),Z7232,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z643 u5 5),Z4380,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1446,(R Z5772 u36 36),Z1446,Z1446⟩,⟨(R Z2433 u103 103),Z6691,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3276,Z7361,Z3276,Z3276⟩⟩,⟨⟨Z776,Z4732,Z776,Z776⟩,⟨Z1649,Z6026,Z1649,Z1649⟩,⟨Z2680,(R (R Z6849 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3465,Z7484,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3776,(R (R Z7781 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨Z1040,(R (R Z4869 u8 8) u72 72),Z1040,Z1040⟩,⟨Z2124,Z6316,Z2124,Z2124⟩,⟨(R u121 Z2932 121),Z7144,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z508,(R (R (R Z4012 u8 8) u36 36) u72 72),Z508,Z508⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5415,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,Z6600,Z2345,Z2345⟩,⟨(R u121 Z3144 121),Z7259,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u6 Z682 6),Z4526,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u94 Z1539 94),(R Z5848 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2471,Z6749,Z2471,Z2471⟩,⟨Z3307,(R (R Z7382 u44 44) u108 108),Z3307,Z3307⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4761 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1737 u38 38),Z6150,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z6867 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3546,Z7657,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7685,(R u65 Z22 65)⟩,⟨(R u82 Z911 82),(R (R Z4796 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1847,Z6200,Z1847,Z1847⟩,⟨(R (R Z2801 u86 86) u114 114),(R (R Z7046 u44 44) u108 108),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3833,(R Z7804 u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2168,(R (R Z6465 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u57 Z2954 57),Z7167,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z570,(R Z4084 u36 36),Z570,Z570⟩,⟨(R u91 Z1385 91),(R (R Z5488 u86 86) u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2380,(R Z6625 u104 104),Z2380,Z2380⟩,⟨(R u94 Z3200 94),Z7282,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z733,Z4644,Z733,Z733⟩,⟨(R u91 Z1584 91),Z5962,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2565 u18 18),Z6776,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3353,Z7448,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R (R Z7748 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u91 Z973 91),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),Z6227,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2845,(R (R Z7075 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R (R Z7823 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1199,(R Z5152 u36 36),Z1199,Z1199⟩,⟨(R u37 Z2278 37),(R (R Z6542 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7193,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4276 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1403 27),(R Z5714 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2409,(R (R Z6650 u44 44) u108 108),Z2409,Z2409⟩,⟨Z3258,(R (R Z7336 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z761,Z4700,Z761,Z761⟩,⟨(R Z1632 u30 30),(R (R Z6004 u44 44) u108 108),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2641,(R (R Z6822 u44 44) u108 108),Z2641,Z2641⟩,⟨Z3415,(R (R Z7470 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u65 Z115 65)⟩,⟨Z1022,(R (R (R Z4853 u8 8) u72 72) u114 114),Z1022,Z1022⟩,⟨(R u57 Z2067 57),Z6269,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2903,(R Z7129 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z488,(R (R (R Z3990 u8 8) u72 72) u86 86),Z7840,Z488⟩,⟨(R (R Z1250 u72 72) u86 86),Z5372,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u101 Z2320 101),(R Z6572 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),Z7236,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z665,(R Z4408 u56 56),Z665,Z665⟩,⟨(R Z1470 u30 30),(R (R Z5776 u36 36) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2438,Z6732,Z2438,Z2438⟩,⟨Z3291,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3291,Z3291⟩⟩,⟨⟨Z781,(R (R (R Z4741 u8 8) u36 36) u72 72),Z781,Z781⟩,⟨Z1657,Z6122,Z1657,Z1657⟩,⟨Z2692,Z6855,Z2692,Z2692⟩,⟨Z3475,(R Z7644 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z183,Z3786,Z7785,Z183⟩,⟨(R u21 Z1051 21),(R (R (R Z4883 u8 8) u72 72) u114 114),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2136,(R (R Z6322 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u121 Z2937 121),(R Z7148 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z512,(R (R Z4022 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1330 u30 30),(R Z5426 u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2353 u38 38),(R (R (R Z6604 u44 44) u104 104) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,(R Z7266 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z694 u30 30),Z4542,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5852,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2485 u104 104),(R (R Z6757 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3312,Z7387,Z3312,Z3312⟩⟩,⟨⟨Z810,(R (R Z4765 u8 8) u72 72),Z810,Z810⟩,⟨Z1760,Z6160,Z1760,Z1760⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6871,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3566,(R Z7663 u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R (R Z7669 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R Z824 u72 72),(R (R Z4776 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6170,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u101 Z2740 101),Z6878,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z191,Z3811,Z7790,Z191⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4888 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2148,Z6335,Z2148,Z2148⟩,⟨(R u121 Z2942 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4032 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 (R u82 Z1350 82) 94),(R (R Z5454 u36 36) u86 86),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨Z2362,(R Z6612 u104 104),Z2362,Z2362⟩,⟨(R Z3180 u30 30),(R Z7271 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z704,(R Z4564 u36 36),Z704,Z704⟩,⟨Z1553,Z5886,Z1553,Z1553⟩,⟨(R u121 Z2529 121),Z6762,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,Z7425,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7737,(R u65 Z27 65)⟩,⟨(R (R u82 Z933 82) u114 114),(R (R (R Z4804 u8 8) u72 72) u86 86),(R (R u82 Z933 82) u114 114),(R (R u82 Z933 82) u114 114)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6205 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2806,Z7051,Z2806,Z2806⟩⟩,⟨⟨Z343,Z3841,(R Z7811 u104 104),Z343⟩,⟨Z1180,Z5081,Z1180,Z1180⟩,⟨(R Z2195 u44 44),Z6471,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2976 121),Z7178,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4210,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1391 91),(R Z5500 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2386,(R (R Z6633 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3205,Z7289,Z3205,Z3205⟩⟩,⟨⟨Z747,Z4662,Z747,Z747⟩,⟨(R u91 Z1592 91),Z5972,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2615,Z6784,Z2615,Z2615⟩,⟨Z3376,(R (R Z7454 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3691,(R (R Z7753 u44 44) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨Z985,(R (R (R Z4834 u8 8) u56 56) u72 72),Z985,Z985⟩,⟨(R (R u101 Z1904 101) u103 103),Z6246,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2857 u103 103),Z7081,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z460,Z3881,(R (R Z7828 u44 44) u108 108),Z460⟩,⟨Z1206,(R Z5178 u114 114),Z1206,Z1206⟩,⟨(R u37 Z2291 37),Z6556,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3075 u44 44),Z7198,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z625,Z4312,Z625,Z625⟩,⟨(R u91 Z1424 91),Z5736,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2420,Z6665,Z2420,Z2420⟩,⟨Z3264,Z7353,Z3264,Z3264⟩⟩,⟨⟨Z768,(R Z4716 u56 56),Z768,Z768⟩,⟨Z1641,Z6012,Z1641,Z1641⟩,⟨Z2647,(R Z6840 u104 104),Z2647,Z2647⟩,⟨Z3439,Z7475,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3752,(R Z7774 u104 104),(R u65 Z126 65)⟩,⟨(R u82 Z1029 82),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u121 Z2096 121),Z6284,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2911 u104 104),Z7134,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z498,(R (R Z3998 u8 8) u72 72),Z498,Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5397 u114 114),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2332,Z6584,Z2332,Z2332⟩,⟨(R u57 Z3124 57),Z7252,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z671,Z4460,Z671,Z671⟩,⟨(R u94 Z1527 94),(R Z5781 u36 36),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2449,(R (R Z6741 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3299,(R Z7375 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z790,(R (R Z4754 u8 8) u72 72),Z790,Z790⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6137 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2697 u114 114),(R Z6860 u104 104),(R Z2697 u114 114),(R Z2697 u114 114)⟩,⟨Z3515,Z7649,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7673,(R u1 Z15 1)⟩,⟨(R Z828 u72 72),(R (R Z4782 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1801,Z6186,Z1801,Z1801⟩,⟨Z2771,Z6883,Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3818,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u6 Z1111 6),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z2161,Z6341,Z2161,Z2161⟩,⟨(R u57 Z2947 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4038 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R Z5462 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2369,(R Z6616 u104 104),Z2369,Z2369⟩,⟨Z3192,(R (R Z7275 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u94 Z713 94),(R Z4580 u36 36),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1560 27),(R (R Z5926 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2544,Z6769,Z2544,Z2544⟩,⟨Z3326,Z7429,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),(R (R (R Z4810 u8 8) u72 72) u86 86),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6216,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z2830 u39 39) u56 56),(R Z7060 u104 104),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3860,(R Z7815 u104 104),(R Z352 u103 103)⟩,⟨Z1184,(R Z5088 u86 86),Z1184,Z1184⟩,⟨Z2214,Z6481,Z2214,Z2214⟩,⟨(R Z2998 u114 114),Z7182,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z602,Z4242,Z602,Z602⟩,⟨(R u27 Z1395 27),Z5535,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2394,(R (R Z6642 u44 44) u108 108),Z2394,Z2394⟩,⟨Z3234,(R Z7299 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z753,Z4670,Z753,Z753⟩,⟨Z1606,Z5992,Z1606,Z1606⟩,⟨Z2623,Z6788,Z2623,Z2623⟩,⟨Z3384,(R Z7462 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3707,Z7757,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1011 u18 18),(R (R (R Z4843 u8 8) u72 72) u114 114),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R Z1957 u70 70) u104 104),Z6258,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2889,(R (R Z7111 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z472,(R (R Z3974 u8 8) u72 72),(R (R Z7832 u44 44) u108 108),Z472⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5294 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),Z6562,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3096,Z7229,Z3096,Z3096⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4355 u56 56) u86 86),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),Z5752,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2429 u103 103),Z6686,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3270,Z7358,Z3270,Z3270⟩⟩,⟨⟨Z773,Z4726,Z773,Z773⟩,⟨(R u94 Z1646 94),Z6020,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2662,Z6845,Z2662,Z2662⟩,⟨Z3449,Z7480,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R (R Z7778 u44 44) u108 108),Z141⟩,⟨Z1033,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1033,Z1033⟩,⟨Z2112,Z6303,Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z7139,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z504,(R (R Z4006 u8 8) u72 72),Z504,Z504⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5404 u56 56) u114 114),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2339,Z6592,Z2339,Z2339⟩,⟨(R u121 Z3138 121),Z7256,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4504,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u94 Z1533 94),(R Z5811 u56 56),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2456 u44 44),Z6745,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3304,(R (R Z7379 u44 44) u108 108),Z3304,Z3304⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1712,(R (R Z6144 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u37 Z2703 37),(R (R Z6864 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3524,Z7654,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7677,(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4792 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1814 u103 103),Z6195,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2781,Z7043,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3824,(R (R (R Z7801 u44 44) u104 104) u108 108),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1152 21),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2165 u108 108),Z6460,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2951 57),Z7162,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z560,(R (R Z4046 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1382 91),(R (R (R Z5469 u36 36) u56 56) u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2377,(R Z6620 u104 104),Z2377,Z2377⟩,⟨(R u94 Z3197 94),Z7279,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z726,Z4612,Z726,Z726⟩,⟨(R u27 Z1571 27),Z5958,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2558,Z6773,Z2558,Z2558⟩,⟨Z3341,(R Z7445 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z7745 u104 104),Z35⟩,⟨(R u91 Z967 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z6223,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,Z7070,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R (R Z7820 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z5108,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2221 u108 108),Z6536,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7187,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4250,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1400 27),(R Z5710 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2404 u39 39),(R (R Z6646 u44 44) u108 108),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3247,Z7333,Z3247,Z3247⟩⟩,⟨⟨Z758,(R Z4684 u114 114),Z758,Z758⟩,⟨(R Z1629 u30 30),(R Z5999 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2632,Z6792,Z2632,Z2632⟩,⟨Z3390,(R Z7467 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,Z7762,(R u1 Z99 1)⟩,⟨(R u82 Z1018 82),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z6264 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2896,Z7115,Z2896,Z2896⟩⟩,⟨⟨Z481,(R (R Z3982 u8 8) u72 72),Z7837,Z481⟩,⟨Z1245,Z5356,Z1245,Z1245⟩,⟨(R u101 Z2313 101),(R Z6569 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3102 u108 108),Z7233,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z647,(R Z4400 u114 114),Z647,Z647⟩,⟨Z1447,(R Z5773 u36 36),Z1447,Z1447⟩,⟨(R Z2434 u103 103),Z6696,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3277,(R Z7362 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z777,(R (R Z4733 u8 8) u72 72),Z777,Z777⟩,⟨Z1650,Z6028,Z1650,Z1650⟩,⟨Z2681,Z6850,Z2681,Z2681⟩,⟨Z3469,Z7486,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3780,Z7782,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1043 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2126,(R Z6317 u104 104),Z2126,Z2126⟩,⟨(R u121 Z2933 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z509,(R (R Z4014 u8 8) u72 72),Z509,Z509⟩,⟨Z1307,Z5417,Z1307,Z1307⟩,⟨Z2348,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2348,Z2348⟩,⟨(R u121 Z3149 121),Z7262,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z684,Z4536,Z684,Z684⟩,⟨(R u94 Z1542 94),(R Z5849 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2477,Z6752,Z2477,Z2477⟩,⟨Z3308,Z7384,Z3308,Z3308⟩⟩,⟨⟨Z806,(R (R (R Z4762 u8 8) u72 72) u114 114),Z806,Z806⟩,⟨Z1749,Z6152,Z1749,Z1749⟩,⟨(R u37 Z2714 37),(R (R Z6868 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3550,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7733 u104 104),(R u65 Z23 65)⟩,⟨(R u82 Z923 82),(R (R (R Z4799 u8 8) u72 72) u86 86),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1848,(R Z6201 u104 104),Z1848,Z1848⟩,⟨(R (R Z2802 u86 86) u114 114),Z7047,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3835,(R Z7805 u104 104),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1162 21),Z4912,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2169 u108 108),(R (R Z6466 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2955 57),Z7170,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z576,Z4112,Z576,Z576⟩,⟨(R u91 Z1387 91),(R Z5489 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2381,(R Z6626 u104 104),Z2381,Z2381⟩,⟨Z3201,Z7283,Z3201,Z3201⟩⟩,⟨⟨Z737,(R Z4651 u114 114),Z737,Z737⟩,⟨(R u91 Z1585 91),Z5964,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2567 u18 18),Z6777,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3359,Z7449,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3668,(R (R Z7749 u44 44) u108 108),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z977 91),(R (R Z4826 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),Z6228,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,Z7076,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R Z7824 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R Z1200 u85 85),(R Z5172 u114 114),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2284 37),(R (R Z6543 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7194 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4292 u114 114),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1404 27),Z5718,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2411,(R (R Z6652 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3259,Z7337,Z3259,Z3259⟩⟩,⟨⟨Z763,Z4704,Z763,Z763⟩,⟨(R u94 Z1634 94),Z6005,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2642,Z6823,Z2642,Z2642⟩,⟨Z3417,(R (R Z7471 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R Z7770 u104 104),(R u65 Z116 65)⟩,⟨Z1025,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1025,Z1025⟩,⟨(R u57 Z2070 57),Z6270,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2906 u104 104),(R (R Z7130 u44 44) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z489,(R (R (R Z3991 u8 8) u72 72) u86 86),Z7846,Z489⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z5376 u36 36) u114 114),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u101 Z2322 101),(R (R Z6574 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3110 57),Z7248,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z666,Z4412,Z666,Z666⟩,⟨(R u94 Z1476 94),(R (R Z5777 u36 36) u114 114),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2439,Z6733,Z2439,Z2439⟩,⟨Z3292,(R Z7371 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z783,(R (R Z4744 u8 8) u72 72),Z783,Z783⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6124,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2693,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2693,Z2693⟩,⟨Z3508,(R (R Z7645 u44 44) u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z187,Z3787,Z7786,Z187⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4884 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2139 u44 44),(R (R Z6324 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2938 121),(R Z7149 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4023 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1332 u18 18) u30 30),(R Z5430 u86 86),(R (R Z1332 u18 18) u30 30),(R (R Z1332 u18 18) u30 30)⟩,⟨(R Z2354 u38 38),(R Z6605 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3160,(R Z7267 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z698,Z4546,Z698,Z698⟩,⟨(R u94 Z1549 94),(R (R Z5853 u56 56) u114 114),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6758,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3313,Z7390,Z3313,Z3313⟩⟩,⟨⟨Z813,(R (R Z4766 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1761 u114 114),Z6162,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u101 Z2729 101),Z6872,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3568,(R Z7664 u104 104),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36387 ok36387)
