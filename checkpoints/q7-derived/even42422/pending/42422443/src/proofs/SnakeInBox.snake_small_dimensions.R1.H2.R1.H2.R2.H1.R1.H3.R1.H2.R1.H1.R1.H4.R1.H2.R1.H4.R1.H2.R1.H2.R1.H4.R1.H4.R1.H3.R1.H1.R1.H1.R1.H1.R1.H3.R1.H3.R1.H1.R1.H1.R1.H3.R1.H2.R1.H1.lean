import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 8707800029585975410702) (lf 57349)) (node (lf 6912598055) (lf 10201464856) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728417) (lf 9150611975841031946284) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788193594314358828) (lf 127550328717363) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 900812294652502148) (lf 3228009) (lf 10737713184) (lf 900812294652502148)) (node (lf 131403519221927) (lf 12080513076) (lf 131403519221927) (lf 131403519221927)) (node (lf 184725470445649) (lf 139652204839024) (lf 184725470445649) (lf 184725470445649)) (node (lf 2007267) (lf 8560009900915381501960) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 1736843) (lf 999902477677985828) (lf 14429642899)) (node (lf 1564839) (lf 963880281621315608) (lf 1564839) (lf 1564839)) (node (lf 1144037465621479638) (lf 135799081844748) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114816699) (lf 8191048000041778364428) (lf 17114816699) (lf 17114816699))) (node (node (lf 86441664369572064459407374) (lf 1026927929504596020) (lf 1062946276331012144) (lf 86441664369572064459407374)) (node (lf 106115557187757) (lf 1008892085954936860) (lf 106115557187757) (lf 106115557187757)) (node (lf 61029808365639) (lf 936836691409895456) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002337) (lf 9445777877827245113356) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597575) (lf 3178821) (lf 8781370839695903424538) (lf 1597575)) (node (lf 57727112224777) (lf 139648446742556) (lf 57727112224777) (lf 57727112224777)) (node (lf 21744091140) (lf 116561655840826) (lf 21744091140) (lf 21744091140)) (node (lf 62129856897071) (lf 1112518865231642718) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828891447050372) (lf 3391859) (lf 129753110380576) (lf 918828891447050372)) (node (lf 62125695688745) (lf 123158187999296) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376054867) (lf 1117018059967430756) (lf 6376054867) (lf 6376054867)) (node (lf 8121131109) (lf 114358336749576) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 17046790270) (lf 1062971565098647588) (lf 12416393353)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 794705) (lf 720654009127665678) (lf 794705) (lf 794705)) (node (lf 139104664527037) (lf 9395535884) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7010483411371519295630) (lf 117661167542358) (lf 999902477678067772) (lf 7010483411371519295630)) (node (lf 139100905971869) (lf 8412679154799943008286) (lf 139100905971869) (lf 139100905971869)) (node (lf 66528037642343) (lf 135803645329444) (lf 66528037642343) (lf 66528037642343)) (node (lf 3252619) (lf 87970459942926) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122437) (lf 3342667) (lf 129752707727386) (lf 1122437)) (node (lf 1044931881915957384) (lf 125355600674856) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 876555) (lf 9371954901322555981888) (lf 876555) (lf 876555)) (node (lf 1144045712696983726) (lf 7674476113383164837896) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1812127763) (lf 3441021) (lf 1044923081460072480) (lf 1812127763)) (node (lf 97318457409704) (lf 15034122336) (lf 97318457409704) (lf 97318457409704)) (node (lf 778331) (lf 74770213535752) (lf 778331) (lf 778331)) (node (lf 2023543) (lf 1044909887320539144) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 122058407919676) (lf 1286173)) (node (lf 105016045559963) (lf 900814493943431196) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668512) (lf 806232304564568090) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358756543) (lf 129751768203276) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 87046201075363972919820312) (lf 117660831318102) (lf 1062977062656868422) (lf 87046201075363972919820312)) (node (lf 8523341855) (lf 9298167911833444024360) (lf 8523341855) (lf 8523341855)) (node (lf 136904835899561) (lf 16577429564) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211535) (lf 1062927584633061390) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188963496369373188) (lf 3277149) (lf 999883785980395546) (lf 1188963496369373188)) (node (lf 130304007577741) (lf 138550008840236) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 126457259884646) (lf 5436465223) (lf 5436465223)) (node (lf 62129722499121) (lf 8781289765007005958152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295670941) (lf 10604339230) (lf 9445795903220870905888) (lf 14295670941)) (node (lf 11363716799950966136882) (lf 15301738596) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 191323345518620) (lf 1153019920025387016) (lf 191323345518620) (lf 191323345518620)) (node (lf 1153058410315284712) (lf 6493893502061884063756) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386186381) (lf 92368305782824) (lf 127558247841886) (lf 103914386186381)) (node (lf 68723570860077) (lf 954865386053386268) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 1062934181702950938) (lf 7047258149) (lf 7047258149)) (node (lf 70927023743073) (lf 999876089399001100) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8265006124671624773784) (lf 126456924340326) (lf 8781695136252470034526) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 9298023798844391161900) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040943843) (lf 17181892736) (lf 16040943843) (lf 16040943843)) (node (lf 3375401) (lf 8707655914397899292686) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 8781650056275731136526) (lf 155655)) (node (lf 15503532199) (lf 92369446043676) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 109962840637486) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127590573) (lf 135805524607046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 221195) (lf 3244397) (lf 936836688792289312) (lf 221195)) (node (lf 131403384938639) (lf 105565599039546) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027423944) (lf 9371954913417183887446) (lf 14027423944) (lf 14027423944)) (node (lf 2023651) (lf 9127100424) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 15033524320) (lf 114354578571300) (lf 7895918115861830975622)) (node (lf 2023591) (lf 1008922874964869144) (lf 2023591) (lf 2023591)) (node (lf 1144036915530088606) (lf 1112511163147206668) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 2072701) (lf 9445426597056309575692) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326811) (lf 878307492936286266) (lf 8560226095687728234544) (lf 122606352326811)) (node (lf 139100906021045) (lf 1035913683719208988) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777123) (lf 1112516662047604768) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358772929) (lf 5903651735997144842254) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335443) (lf 3293509) (lf 84667093254170) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 123155906297886) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12027736550504854511622) (lf 1135023666813173818) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826438324271) (lf 1153057309863182440) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 43433863667727) (lf 3252619) (lf 7674638256163890004000) (lf 43433863667727)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 1135043453861691504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 130851011411976) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 1026927927625547800) (lf 1153051255569743908) (lf 32437673631771)) (node (lf 16711622837) (lf 6346436651858344083484) (lf 16711622837) (lf 16711622837)) (node (lf 6510223393) (lf 9529876494) (lf 6510223393) (lf 6510223393)) (node (lf 1139548161054703804) (lf 936825693676011532) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8191210140627843072142) (lf 117661972848726) (lf 1153024867290366012) (lf 8191210140627843072142)) (node (lf 9298023808194401697948) (lf 9297996775047603634216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454227497) (lf 135805256138788) (lf 62129454227497) (lf 62129454227497)) (node (lf 3383707) (lf 7674566188674247294990) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3260753) (lf 792718201510559770) (lf 4764803079)) (node (lf 33538393350181) (lf 138549740404776) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925325) (lf 1144019866925006912) (lf 1925325) (lf 1925325)) (node (lf 62129856946225) (lf 8781280757807751200776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403111059) (lf 3383707) (lf 8191291205416773091360) (lf 10403111059)) (node (lf 1466419) (lf 16644735096) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 9127223304) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 8191291192222633558024) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025421) (lf 107212987826206) (lf 140750105870396) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 9150359765465805717532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 10335182874) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 792710504929165324) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357631641) (lf 123158389456992) (lf 1153051255569743942) (lf 88521357631641)) (node (lf 17114341567) (lf 1035920280788975656) (lf 17114341567) (lf 17114341567)) (node (lf 1117020816129425576) (lf 13960110160) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326223) (lf 9530032142) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188972293469052932) (lf 3211615) (lf 1153006175592693786) (lf 1188972293469052932)) (node (lf 129754184654988) (lf 105564793733166) (lf 129754184654988) (lf 129754184654988)) (node (lf 6375989319) (lf 139651399532656) (lf 6375989319) (lf 6375989319)) (node (lf 70926083956785) (lf 6936669400828223897608) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 954862087250788484) (lf 11543863340) (lf 13959299108) (lf 954862087250788484)) (node (lf 1098981675520925874) (lf 136354877866086) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701855) (lf 1112473779751305228) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315186360) (lf 8190993956846249820172) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12684861581) (lf 783720902490964012) (lf 129757942218856) (lf 12684861581)) (node (lf 68723839311925) (lf 864776897878818844) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598678076773038304280612) (lf 87968916471840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590881) (lf 1152998479011299340) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1335331) (lf 136352529055856) (lf 9445804950002544263272) (lf 1335331)) (node (lf 96718788228421268019740704) (lf 109962706419756) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129722712165) (lf 999897535378866224) (lf 62129722712165) (lf 62129722712165)) (node (lf 3522857) (lf 8560136005003482988558) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 9445804900524521013262) (lf 1106053)) (node (lf 15503581351) (lf 105563585773596) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 1135002771931398190) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1135037413930401964) (lf 1112511167710609488) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1155085) (lf 3211631) (lf 1071944679626670112) (lf 1155085)) (node (lf 1071953480082833550) (lf 126456320278586) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 9298194964217533874272) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 936823494652755976) (lf 2056403) (lf 2056403))) (node (node (lf 31338296188937) (lf 15436177510) (lf 130849266253860) (lf 31338296188937)) (node (lf 4362543157) (lf 1008889886931681304) (lf 4362543157) (lf 4362543157)) (node (lf 8657838175) (lf 1062947927746248716) (lf 8657838175) (lf 8657838175)) (node (lf 8389566573) (lf 6936696424625011425292) (lf 8389566573) (lf 8389566573))) (node (node (lf 122606352326799) (lf 1008911878976176192) (lf 8707863098672456384560) (lf 122606352326799)) (node (lf 106115557138605) (lf 1144000075715706908) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870068535266394278) (lf 1466404) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956119745) (lf 6936669404126758780942) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1062934181702828058) (lf 1089541)) (node (lf 128104984289447) (lf 94569274638376) (lf 128104984289447) (lf 128104984289447)) (node (lf 127557309112456) (lf 1144024269400817728) (lf 127557309112456) (lf 127557309112456)) (node (lf 110621361578709332567638062) (lf 5239505895649074839560) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 8781442900588476366880) (lf 9961593105864873598986)) (node (lf 11216124835161333678124) (lf 15034024032) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272537) (lf 135799081689100) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 8191147077034557440008) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421711769747) (lf 774704907143184412) (lf 114361021104176) (lf 87421711769747)) (node (lf 12416524441) (lf 756690506821730332) (lf 12416524441) (lf 12416524441)) (node (lf 8657838113) (lf 1112492471583473678) (lf 8657838113) (lf 8657838113)) (node (lf 115457138711704186634747998) (lf 1071933684510392332) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 35736342749209) (lf 136353670062200) (lf 9445795918614033694780) (lf 35736342749209)) (node (lf 4362592315) (lf 1035937876733116456) (lf 4362592315) (lf 4362592315)) (node (lf 13282196226605860028456) (lf 135805524607012) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326217) (lf 8781370833098833657870) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 8707655920994969059354) (lf 9597689991)) (node (lf 59927477755949) (lf 105564659515436) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 14228717680) (lf 1925339) (lf 1925339)) (node (lf 70926084202577) (lf 639585916293333000) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12147990675) (lf 3506559) (lf 9445669802431304302624) (lf 12147990675)) (node (lf 417811) (lf 125358687682646) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 846775145363636232) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 8781650052977196253192) (lf 2039929) (lf 2039929))) (node (node (lf 2214830093) (lf 1144021518340046878) (lf 15838576710) (lf 2214830093)) (node (lf 35738222026805) (lf 783712104586002460) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772459235) (lf 1112485875318915098) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 8707655913298387664908) (lf 2105473) (lf 2105473))) (node (node (lf 123705863954585) (lf 1144037459983581280) (lf 8781650092559614853200) (lf 123705863954585)) (node (lf 12819226783) (lf 1116985074618597416) (lf 12819226783) (lf 12819226783)) (node (lf 1117020815994978472) (lf 15570722920) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3440927) (lf 129751902421006) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370117) (lf 3342687) (lf 8781587012478017601562) (lf 110511187370117)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 1117015867118256224) (lf 6375989263) (lf 6375989263)) (node (lf 111225898279995991730552880) (lf 8559982879317617229832) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2080579607) (lf 13087703092) (lf 15972810788) (lf 2080579607)) (node (lf 1515699) (lf 17046683760) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 1112477078286237708) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615675) (lf 9445372553860781031436) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165851) (lf 1008913530458210348) (lf 140753327095916) (lf 52229017165851)) (node (lf 33538661785629) (lf 1026930676673052700) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008067021611234) (lf 792721498770374688) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889394241) (lf 8781587004781436207116) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744829) (lf 1026937274816561196) (lf 141300197744829) (lf 141300197744829)) (node (lf 68727060930661) (lf 1112518862144634928) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244337) (lf 936826793187917838) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 720660607472500762) (lf 1597573)) (node (lf 26940786663461) (lf 125354795368476) (lf 26940786663461) (lf 26940786663461)) (node (lf 1859779) (lf 9297996781644673400884) (lf 1859779) (lf 1859779)) (node (lf 62129856929895) (lf 1112518864292118608) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9887652997285959254020) (lf 3441009) (lf 10737991712) (lf 9887652997285959254020)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1035953266137808996) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1152996279987765256) (lf 1728691) (lf 1728691))) (node (node (lf 10268893321) (lf 16644137080) (lf 1062963868517138468) (lf 10268893321)) (node (lf 4362543129) (lf 1026904285441196056) (lf 4362543129) (lf 4362543129)) (node (lf 6510338081) (lf 1112519959240359948) (lf 6510338081) (lf 6510338081)) (node (lf 139105067180221) (lf 8560009903114404757516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014032031887) (lf 1116998270033264704) (lf 8781713125362212110384) (lf 105014032031887)) (node (lf 139101174472877) (lf 7084324430306089467934) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908841) (lf 4698038308) (lf 1908841) (lf 1908841)) (node (lf 1157564758855778496) (lf 8707556835206096961550) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 10335338522) (lf 2483134469)) (node (lf 128104984289417) (lf 105564391079976) (lf 128104984289417) (lf 128104984289417)) (node (lf 745551) (lf 963875880890449984) (lf 745551) (lf 745551)) (node (lf 139654017663206) (lf 76974940848136) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86871016292486) (lf 3219847) (lf 8707709967489032486944) (lf 86871016292486)) (node (lf 106114751783081) (lf 16644636792) (lf 106114751783081) (lf 106114751783081)) (node (lf 189122443132952) (lf 639585917299965960) (lf 189122443132952) (lf 189122443132952)) (node (lf 16443547861) (lf 8707709954294892953608) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043492070650799079562) (lf 963856091493089308) (lf 130853695766576) (lf 8043492070650799079562)) (node (lf 1531963) (lf 6420241642551826022428) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 1112516660839645198) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985951) (lf 9395814412) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53330676293661) (lf 1008923977362178134) (lf 1153035862406725702) (lf 53330676293661)) (node (lf 4228341791) (lf 116559507750952) (lf 4228341791) (lf 4228341791)) (node (lf 136904835915977) (lf 140754065293348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260685) (lf 78070023487502) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3277145) (lf 8560136011600552755226) (lf 11208351879)) (node (lf 59926403915789) (lf 123156845821996) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 1117015866312949856) (lf 15906513101) (lf 15906513101)) (node (lf 62129722695761) (lf 639585918575034376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474329) (lf 10201686040) (lf 9445732852826087604256) (lf 14295474329)) (node (lf 1466515) (lf 136354475212896) (lf 1466515) (lf 1466515)) (node (lf 191323345518682) (lf 936823497270362120) (lf 191323345518682) (lf 191323345518682)) (node (lf 113643749955258445950943288) (lf 9445795890026731372552) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223397517) (lf 878300894658461736) (lf 127557308317776) (lf 88521223397517)) (node (lf 33539064504365) (lf 900818891990007836) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772442787) (lf 135800021368858) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 8560136003903971360780) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454621) (lf 125357412712548) (lf 9445777915210640457808) (lf 123708011454621)) (node (lf 1581121) (lf 7084387488397454164012) (lf 1581121) (lf 1581121)) (node (lf 8255299691) (lf 15972810803) (lf 8255299691) (lf 8255299691)) (node (lf 3277089) (lf 792711604440793102) (lf 3277089) (lf 3277089)))) (node (node (node (lf 900803497552822404) (lf 3359079) (lf 8781650062872800903194) (lf 900803497552822404)) (node (lf 11142328850567662002214) (lf 14228553780) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580942) (lf 1117019165653139558) (lf 184724396580942) (lf 184724396580942)) (node (lf 958563) (lf 87970057289736) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 13087801408) (lf 999895880608120868) (lf 10671562903)) (node (lf 2023609) (lf 954857689203441688) (lf 2023609) (lf 2023609)) (node (lf 123710025162911) (lf 16577036300) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599003) (lf 6493947545257412608012) (lf 16980599003) (lf 16980599003))) (node (node (lf 52228882915343) (lf 1135014320024813612) (lf 8707709976285125509168) (lf 52228882915343)) (node (lf 95507501207548606221221916) (lf 1117009266290393116) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134156258181349) (lf 87965628260384) (lf 134156258181349) (lf 134156258181349)) (node (lf 116061638510497148659695712) (lf 8781650055176219508748) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 88255274414894044227608580) (lf 105563317338136) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557171377) (lf 1144030865128407084) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788193594314408036) (lf 135802303070268) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 1071934784022298638) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 8781587005880947834894) (lf 90117)) (node (lf 11342766243) (lf 136349643374616) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 864786793483468846) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104127639781) (lf 127555362160710) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1138699) (lf 3309929) (lf 792721498568949792) (lf 1138699)) (node (lf 105015240155279) (lf 136351522422836) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 1135043459767304312) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 8707583853505326350344) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 1736899) (lf 1044938474622779428) (lf 10671546503)) (node (lf 1564823) (lf 1008916277895102488) (lf 1564823) (lf 1564823)) (node (lf 1008928926708973726) (lf 936847138179645452) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16846250171) (lf 8559982881516640485388) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357615255) (lf 107214464221236) (lf 1071953475719970864) (lf 88521357615255)) (node (lf 106115557187741) (lf 9298167905236374257692) (lf 106115557187741) (lf 106115557187741)) (node (lf 61029808136231) (lf 1112511164489383968) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002305) (lf 8781713105571002810380) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1204363) (lf 3195205) (lf 10335059994) (lf 1204363)) (node (lf 57727649128457) (lf 92369580261406) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468229559387799623) (lf 1135017069743407162) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 69826572574767) (lf 1062977067421630568) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707914) (lf 3424627) (lf 130852622024736) (lf 918828892453707914)) (node (lf 62126769446959) (lf 125357211287616) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151175) (lf 1135032458745348196) (lf 5839151175) (lf 5839151175)) (node (lf 8121131061) (lf 122054918258696) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715631349897) (lf 17047249022) (lf 1071978764487606308) (lf 101715631349897)) (node (lf 12953526453) (lf 8264852999531353325596) (lf 12953526453) (lf 12953526453)) (node (lf 1056865) (lf 720654013691068430) (lf 1056865) (lf 1056865)) (node (lf 1153060609606975724) (lf 792710503452672012) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8191075032088930599054) (lf 125357748936804) (lf 1044938474622861372) (lf 8191075032088930599054)) (node (lf 139100905906333) (lf 954857690277183528) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129454243881) (lf 122057803939876) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 6493974567954688507918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 3178833) (lf 130852219371546) (lf 1155205)) (node (lf 1044936279962468488) (lf 126455112319016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1486246157188972554) (lf 1026926275673751616) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 62129856946281) (lf 8190984947447971807240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237139) (lf 3473789) (lf 1062937480237989920) (lf 1237139)) (node (lf 105564995961004) (lf 15302557796) (lf 105564995961004) (lf 105564995961004)) (node (lf 1007707) (lf 98415417786376) (lf 1007707) (lf 1007707)) (node (lf 991351) (lf 1062924286098456584) (lf 991351) (lf 991351))) (node (node (lf 18143888236557) (lf 1144000076588236828) (lf 127555966140476) (lf 18143888236557)) (node (lf 138001394393243) (lf 954857689471877148) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564843680) (lf 1112477079225761818) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 140204578824415) (lf 130851279847436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756967207516225564) (lf 1144031966183538774) (lf 1071984262045827142) (lf 10625756967207516225564)) (node (lf 12953575611) (lf 8486529186987256873000) (lf 12953575611) (lf 12953575611)) (node (lf 128108474212521) (lf 1466438) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244303) (lf 1152999578522648590) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188972292462395396) (lf 3293533) (lf 1044919782925189146) (lf 1188972292462395396)) (node (lf 130304812884109) (lf 139649520484396) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376005711) (lf 1117019164847833190) (lf 6376005711) (lf 6376005711)) (node (lf 70926084153425) (lf 693629111821877256) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 810733705035399300) (lf 13087522846) (lf 11811553316) (lf 810733705035399300)) (node (lf 11363716797751741530148) (lf 136354743648356) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826911) (lf 1153057303420731400) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 6936615359831718608908) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805813389) (lf 107213658914856) (lf 129757271130206) (lf 10805813389)) (node (lf 68723570860061) (lf 9150422815860589019164) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 1062947928685772826) (lf 7852630117) (lf 7852630117)) (node (lf 70927023743041) (lf 1044912086343794700) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1008911880453079196) (lf 1117019164512288870) (lf 8781713150650979549278) (lf 1008911880453079196)) (node (lf 35737953509409) (lf 9371810775139363586092) (lf 35737953509409) (lf 35737953509409)) (node (lf 16846282987) (lf 96761721282608) (lf 16846282987) (lf 16846282987)) (node (lf 3408169) (lf 8781442890692871716878) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286727) (lf 3391803) (lf 8707908115977032499214) (lf 286727)) (node (lf 11745419427) (lf 94568469331996) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 1117009267498352686) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1135037413930598604) (lf 130853897093190) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155211) (lf 3260781) (lf 999887084515000352) (lf 1155211)) (node (lf 131404458745999) (lf 14228602938) (lf 131404458745999) (lf 131404458745999)) (node (lf 15034097868) (lf 1144031961552912470) (lf 15034097868) (lf 15034097868)) (node (lf 2023635) (lf 792708304429416456) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 15033983072) (lf 122052099489828) (lf 1253401)) (node (lf 2023575) (lf 1117009266021957656) (lf 2023575) (lf 2023575)) (node (lf 1843297) (lf 1044933529236733964) (lf 1843297) (lf 1843297)) (node (lf 8658067565) (lf 720652908609404940) (lf 8658067565) (lf 8658067565))) (node (node (lf 88521357582479) (lf 1116994971498381370) (lf 8707800048277673082928) (lf 88521357582479)) (node (lf 103916399599773) (lf 9150620974244193681436) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108608643239) (lf 1062947929088426016) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304224751841) (lf 693632410356760590) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1597587) (lf 3342661) (lf 936833390257405978) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 10604118046) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 8486529196882861523002) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438291503) (lf 1153051258992459884) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879698046982) (lf 3375481) (lf 8191147090228696973344) (lf 9961448981879698046982)) (node (lf 62126769446953) (lf 138551351017536) (lf 62126769446953) (lf 62126769446953)) (node (lf 135254360342678) (lf 1144050653250650224) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980582645) (lf 140746616209416) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590831888008332066826) (lf 1035935126880305176) (lf 1153052355081388068) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 6862945485923151052828) (lf 12953526441) (lf 12953526441)) (node (lf 8657838113) (lf 12013649934) (lf 8657838113) (lf 8657838113)) (node (lf 1153060609204256956) (lf 999876089398722572) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1318945) (lf 123159530528864) (lf 8707863105269526151228) (lf 1318945)) (node (lf 9298023808194401632412) (lf 8412580081105698816040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500738601) (lf 129749620252708) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178761) (lf 8191075022739054264334) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 7674638252865355120666) (lf 4764852231)) (node (lf 26941055082509) (lf 139649252048936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679499) (lf 9298276011418640646208) (lf 1679499) (lf 1679499)) (node (lf 70926084202601) (lf 9445363544462503018504) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14161240211) (lf 3408255) (lf 8560226086891635212320) (lf 14161240211)) (node (lf 434227) (lf 16913170556) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 12013600776) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 8560226073697495678984) (lf 2089207) (lf 2089207))) (node (node (lf 1946378253) (lf 1116979578335592478) (lf 13959299142) (lf 1946378253)) (node (lf 1126003273486450842) (lf 9297933718055750565916) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7181475939) (lf 12013748250) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099733975230) (lf 7674638245168773726220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 106113677910173) (lf 1117015862219309152) (lf 1153052355081388102) (lf 106113677910173)) (node (lf 12819325103) (lf 9150620980841263448104) (lf 12819325103) (lf 12819325103)) (node (lf 1049465172316979368) (lf 16577593424) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162395) (lf 114358739402766) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92919001325703) (lf 3244383) (lf 8191291202118238208026) (lf 92919001325703)) (node (lf 1062952877965025420) (lf 13423198254) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731143) (lf 1008923978503028822) (lf 7449731143) (lf 7449731143)) (node (lf 111225898279995991999184976) (lf 693629114103578632) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 954862087519223940) (lf 13087637548) (lf 14898937892) (lf 954862087519223940)) (node (lf 466983) (lf 138553901154406) (lf 466983) (lf 466983)) (node (lf 69825364418591) (lf 720652909616037900) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 8559928838321111941132) (lf 2056315) (lf 2056315))) (node (node (lf 846764701413228684) (lf 878300894926897196) (lf 130857453863016) (lf 846764701413228684)) (node (lf 35738221912093) (lf 9150449837458353291292) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132963) (lf 10737836064) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590849) (lf 8191291194421656813580) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 124256760676515) (lf 138551552344176) (lf 9445804952201567518828) (lf 124256760676515)) (node (lf 96718788228420168508112928) (lf 1117002670294368300) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68727060930667) (lf 1112511165563125808) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 8707709957593427836942) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3309885) (lf 720660605190799386) (lf 1138821)) (node (lf 15503515783) (lf 13423050780) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 1144009971320356910) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9298226494919463764140) (lf 1062963868517138483) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1206980094170578948) (lf 3285391) (lf 1153009474127298592) (lf 1206980094170578948)) (node (lf 1071961176731410574) (lf 12483166266) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 1135030259722092640) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 999873890375467016) (lf 2056371) (lf 2056371))) (node (node (lf 2214797321) (lf 15436636262) (lf 140746078863396) (lf 2214797321)) (node (lf 3825639465) (lf 9150593950447406153752) (lf 3825639465) (lf 3825639465)) (node (lf 6510338081) (lf 1062926485860220940) (lf 6510338081) (lf 6510338081)) (node (lf 8389500989) (lf 720652910891106316) (lf 8389500989) (lf 8389500989))) (node (node (lf 122608365609119) (lf 1026927930309902400) (lf 8781650074967428808752) (lf 122608365609119)) (node (lf 106115557138589) (lf 9298275991627431346204) (lf 106115557138589) (lf 106115557138589)) (node (lf 1108013067185963174) (lf 2023460) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 1157564759124410592) (lf 693632412638461966) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 872488965) (lf 3260743) (lf 1071941381091786778) (lf 872488965)) (node (lf 128104447402121) (lf 95668786282536) (lf 128104447402121) (lf 128104447402121)) (node (lf 15570903176) (lf 116561118363712) (lf 15570903176) (lf 15570903176)) (node (lf 110621361578709332299202606) (lf 5682227753418909384712) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044522893318) (lf 3473785) (lf 846764695573987360) (lf 81605370723245044522893318)) (node (lf 11216124835161333661736) (lf 15302459492) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120885273) (lf 16576462899) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 8707655911099364409352) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008792731) (lf 837755301926486044) (lf 122057602613296) (lf 102815008792731)) (node (lf 16711622825) (lf 9150341751067296202780) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 936847138313863182) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 1152998479011020812) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53328528793625) (lf 138552693317756) (lf 999913472794427462) (lf 53328528793625)) (node (lf 4362592303) (lf 109962437984296) (lf 4362592303) (lf 4362592303)) (node (lf 136904835916005) (lf 130853897093156) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178765) (lf 9529753614) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 8781442897289941483546) (lf 10134560903)) (node (lf 59926672416781) (lf 13423181868) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794187) (lf 1008923977697722454) (lf 1794187) (lf 1794187)) (node (lf 70926084202545) (lf 78074452492296) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14295474323) (lf 3539327) (lf 8560289137286418513952) (lf 14295474323)) (node (lf 1482931) (lf 14362214486) (lf 1482931) (lf 1482931)) (node (lf 1126021967331868826) (lf 1112492471180820488) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8121131113) (lf 9445732839631948070920) (lf 8121131113) (lf 8121131113))) (node (node (lf 4093911069) (lf 774711504212951080) (lf 15972810822) (lf 4093911069)) (node (lf 35738222026797) (lf 9150368772665060474908) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789603) (lf 1112492472388780058) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 8781442889593360089100) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123708011454623) (lf 1144037463741677664) (lf 9445732879214366670928) (lf 123708011454623)) (node (lf 17114325167) (lf 6862999537914772619308) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 16577790056) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 130851414065166) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 9445669799132769419290) (lf 110512261111941)) (node (lf 61026184060943) (lf 102266661453876) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 1035953272848695396) (lf 7449731087) (lf 7449731087)) (node (lf 111225898279994892218925104) (lf 8707556831907562078216) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5838675991) (lf 12483387450) (lf 17180917796) (lf 5838675991)) (node (lf 1564857) (lf 138555109113976) (lf 1564857) (lf 1564857)) (node (lf 140202833862875) (lf 98415686221836) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523833403) (lf 5903651734897633214476) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022421519) (lf 1026927928967725100) (lf 140753461313646) (lf 18144022421519)) (node (lf 68723570810925) (lf 109961632677916) (lf 68723570810925) (lf 68723570810925)) (node (lf 129757943210210) (lf 792721503333777440) (lf 129757943210210) (lf 129757943210210)) (node (lf 70926621089889) (lf 9445669791436188024844) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 55528894341157) (lf 1144050654123114616) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 1035944474071318572) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129722662957) (lf 1071955129416925232) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309873) (lf 999877188910628878) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 7674566195271317061658) (lf 1138823)) (node (lf 31339370061861) (lf 10469900316) (lf 31339370061861) (lf 31339370061861)) (node (lf 2654308) (lf 9298023803242437673012) (lf 2654308) (lf 2654308)) (node (lf 69826572574827) (lf 1071971072536854608) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552966797) (lf 3457393) (lf 114359947362336) (lf 112711552966797)) (node (lf 26941189365801) (lf 13423345728) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 9150621013826612281444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 96766150443016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929289) (lf 16644595832) (lf 1071971067906097188) (lf 88520954929289)) (node (lf 8120705081) (lf 1143997876692451352) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329681) (lf 1153019920293822476) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719085) (lf 8707583855704349605900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218076303) (lf 1116999922857476160) (lf 9445795912016963928112) (lf 122606218076303)) (node (lf 139101174472861) (lf 954857689606094878) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129454243941) (lf 12013060132) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157563659344150720) (lf 8781343811501069385742) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 106501) (lf 3195211) (lf 114359544709146) (lf 106501)) (node (lf 128105521160329) (lf 13423149096) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 1008911877164236864) (lf 876623) (lf 876623)) (node (lf 131407344877742) (lf 6493884492663606050824) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95667109314694) (lf 3375485) (lf 8781496943784004911136) (lf 95667109314694)) (node (lf 106114751766697) (lf 16913072252) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549304248956272664) (lf 806222407751811080) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547829) (lf 8781496930589865377800) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539944263818) (lf 1026927927893983260) (lf 140749300564016) (lf 8043618172539944263818)) (node (lf 11585104751533025091634) (lf 6641602571436743295004) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345375905) (lf 1062927584633184270) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358985919) (lf 114358605185036) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 53330676293657) (lf 1026938375871692886) (lf 1044957166320730182) (lf 53330676293657)) (node (lf 8523341883) (lf 1135023665605214248) (lf 8523341883) (lf 8523341883)) (node (lf 136904835915945) (lf 12013928496) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 936826793187639310) (lf 3293453) (lf 3293453)))) (node (node (node (lf 747680011046158471) (lf 3178845) (lf 8707709964190497603610) (lf 747680011046158471)) (node (lf 59927477723149) (lf 125355869110316) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027432077) (lf 1035953272043389028) (lf 14027432077) (lf 14027432077)) (node (lf 62129722695729) (lf 7674485120582419595272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147957893) (lf 13087473688) (lf 8707908125872637149216) (lf 12147957893)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 191321466421276) (lf 999897532694511624) (lf 191321466421276) (lf 191321466421276)) (node (lf 141303956283625) (lf 5903597691702104670220) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914654638235) (lf 116559507972136) (lf 129756331606096) (lf 103914654638235)) (node (lf 33539064504349) (lf 9297969746852769595420) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 999897533902471194) (lf 1876069) (lf 1876069)) (node (lf 70927023808625) (lf 8707709956493916209164) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 123708011454617) (lf 1117018065000661092) (lf 8781713142954398154832) (lf 123708011454617)) (node (lf 70922862583857) (lf 954865387127128108) (lf 70922862583857) (lf 70922862583857)) (node (lf 16040960235) (lf 15973376110) (lf 16040960235) (lf 16040960235)) (node (lf 3326241) (lf 7674638246268285353998) (lf 3326241) (lf 3326241)))) (node (node (node (lf 900812293645844612) (lf 3408231) (lf 8707908122574102265882) (lf 900812293645844612)) (node (lf 91277957943850287122137102) (lf 123157382692916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184725470322766) (lf 1135033564162654310) (lf 184725470322766) (lf 184725470322766)) (node (lf 111830139851395718072385586) (lf 6936696422425988169736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 1638411) (lf 1062946276330831908) (lf 10268893319)) (node (lf 1564851) (lf 8264925054926368129048) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 806241099718197260) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980598971) (lf 6936669403027247153164) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882882575) (lf 95666840666158) (lf 936845484885590064) (lf 52228882882575)) (node (lf 95509714830349899919622172) (lf 1135023664799907868) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1892455) (lf 135800424022048) (lf 1892455) (lf 1892455)) (node (lf 116061638510497148122693696) (lf 9445732841830971326476) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 1368103) (lf 14228324376) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 8412724198492798189612) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429734148749317144620) (lf 999902483382517820) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473717) (lf 1152999578522927118) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 8560289127390813863950) (lf 155653)) (node (lf 11745435815) (lf 138548666662936) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 9298023799943902789678) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307900350637) (lf 135805256138822) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 106507) (lf 3178861) (lf 846764694902702112) (lf 106507)) (node (lf 131404458762415) (lf 138550545711156) (lf 131404458762415) (lf 131404458762415)) (node (lf 123159329734856) (lf 1144050659022061688) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007219) (lf 8781370829800298774536) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 14362435670) (lf 1062952873400696868) (lf 14429708439)) (node (lf 2023615) (lf 1117002668952191000) (lf 2023615) (lf 2023615)) (node (lf 1144037465621479582) (lf 1112503466565697548) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16846119099) (lf 8707556834106585333772) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357615247) (lf 1116999922052169780) (lf 1153018270220599344) (lf 88521357615247)) (node (lf 139101174472891) (lf 9371954881531346681884) (lf 139101174472891) (lf 139101174472891)) (node (lf 108203214782563847118798886) (lf 1044923081459916832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969569) (lf 9445795892225754628108) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1335435) (lf 3227973) (lf 792718200034066458) (lf 1335435)) (node (lf 89464347826477860678582308) (lf 94568603549726) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1468220762757849094) (lf 116560715710522) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 69826438324327) (lf 1112518865902731368) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046286980775231620) (lf 3473779) (lf 140748226822176) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 126456722931776) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054855) (lf 1144039658134306916) (lf 6376054855) (lf 6376054855)) (node (lf 8389566565) (lf 127552476479496) (lf 8389566565) (lf 8389566565))) (node (node (lf 828750302635278472) (lf 702645114081869848) (lf 1071984262045827108) (lf 828750302635278472)) (node (lf 12416622761) (lf 711654510547943452) (lf 12416622761) (lf 12416622761)) (node (lf 794657) (lf 78068748419086) (lf 794657) (lf 794657)) (node (lf 1153060609606975676) (lf 846753699786424332) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627843104918) (lf 126457260564582) (lf 1062952873400778812) (lf 8191210140627843104918)) (node (lf 7084401006900703232156) (lf 954858789788827688) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66527500754985) (lf 135804584968228) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326211) (lf 6936696425724523053070) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3211601) (lf 140747824168986) (lf 1105927)) (node (lf 1044936280432255112) (lf 11275206696) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1679555) (lf 1116998268758130752) (lf 1679555) (lf 1679555)) (node (lf 70926084202605) (lf 8559919828922833928200) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269907) (lf 3539325) (lf 1071944679626948640) (lf 1269907)) (node (lf 105564995961000) (lf 15436775526) (lf 105564995961000) (lf 105564995961000)) (node (lf 745499) (lf 74774776938504) (lf 745499) (lf 745499)) (node (lf 1040503) (lf 1071931485487415304) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477275) (lf 878294296917508126) (lf 129754989428796) (lf 33537319477275)) (node (lf 855787295844221082) (lf 8486276978811053899804) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564843680) (lf 98416625745946) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 140203773386943) (lf 140746884644876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756967207516225560) (lf 1026943873429831776) (lf 1153049056546455622) (lf 10625756967207516225560)) (node (lf 12953575599) (lf 1026913081534218280) (lf 12953575599) (lf 12953575599)) (node (lf 136904835670185) (lf 2023494) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260687) (lf 96766553096206) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740061028098481635332) (lf 3342685) (lf 1062934181703106586) (lf 9740061028098481635332)) (node (lf 103365905588364) (lf 98967723868206) (lf 103365905588364) (lf 103365905588364)) (node (lf 7449747535) (lf 136352864600176) (lf 7449747535) (lf 7449747535)) (node (lf 70926084153393) (lf 84671522357256) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 954848893111255172) (lf 11275427880) (lf 12616957988) (lf 954848893111255172)) (node (lf 12685090997) (lf 138553766936676) (lf 12685090997) (lf 12685090997)) (node (lf 69825498701911) (lf 806222408020246540) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284664) (lf 639588117598289932) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684894365) (lf 1116999921246863400) (lf 130856782774366) (lf 12684894365)) (node (lf 35738221977645) (lf 9297996768450533867548) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 1062934182441615386) (lf 7315693605) (lf 7315693605)) (node (lf 70927023611969) (lf 1062926485121712140) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1008911880453079192) (lf 1144040762276560998) (lf 8781713156148537688168) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 116561655726124) (lf 70922862469153) (lf 70922862469153)) (node (lf 1126030764565946594) (lf 98418102419504) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3424553) (lf 846754799969337358) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 8781695092272004923406) (lf 286739)) (node (lf 15503515811) (lf 95667980976156) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 9150593962542034059310) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1135037413930598572) (lf 135805658841158) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171595) (lf 3309933) (lf 1044923081459793952) (lf 1171595)) (node (lf 855780697969049742) (lf 123157785346106) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15034097864) (lf 1026943867859796064) (lf 15034097864) (lf 15034097864)) (node (lf 2023603) (lf 846751500763168776) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 15301959780) (lf 127550328717348) (lf 18143619768329)) (node (lf 9076653869361316282518) (lf 1144030863786229784) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 794719) (lf 1112516660705427468) (lf 794719) (lf 794719)) (node (lf 70926889492541) (lf 87970325725196) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606352326807) (lf 1144021520219095098) (lf 8781587024572645507120) (lf 122606352326807)) (node (lf 139100906021037) (lf 1116978477548830748) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 1112518861070893088) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751809) (lf 84671925010446) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597603) (lf 3162439) (lf 999883785980117018) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 136350046027806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15570960585) (lf 9298194943326812946490) (lf 15570960585) (lf 15570960585)) (node (lf 110621361578709332567834702) (lf 1153057310131617900) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9961593097067773902854) (lf 3408249) (lf 8560081971703559094304) (lf 9961593097067773902854)) (node (lf 91882494649641645491191848) (lf 139650862661696) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135254830145686) (lf 1144052852273938544) (lf 135254830145686) (lf 135254830145686)) (node (lf 16712114405) (lf 792708305905909768) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897477251082) (lf 107212585173016) (lf 103365904662576) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 954855490448588828) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 16577052686) (lf 8657838161) (lf 8657838161)) (node (lf 2089087) (lf 1044912086343516172) (lf 2089087) (lf 2089087))) (node (node (lf 18144022470681) (lf 125358554243172) (lf 8781650081564498575420) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 963880282695057448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66528037642281) (lf 129754385448996) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211529) (lf 8560009904213916385294) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3342673) (lf 8191147086930162090010) (lf 4764917767)) (node (lf 59926672416805) (lf 95669054717996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794243) (lf 117661972889686) (lf 1794243) (lf 1794243)) (node (lf 62129856913489) (lf 5682236760618164142088) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537345171) (lf 3441023) (lf 8707800039481580060704) (lf 10537345171)) (node (lf 483379) (lf 17047388286) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 16577003528) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 8707800026287440527368) (lf 2023655) (lf 2023655))) (node (node (lf 4093878299) (lf 1116999920575774750) (lf 14898937926) (lf 4093878299)) (node (lf 1126004372998078618) (lf 9371720694350722990108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 16577151002) (lf 7181492323) (lf 7181492323)) (node (lf 9445881518900173848766) (lf 8191147079233580695564) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123705863954589) (lf 1117015865977405536) (lf 8560289163674697580624) (lf 123705863954589)) (node (lf 12819325087) (lf 9298194933431208296488) (lf 12819325087) (lf 12819325087)) (node (lf 9150634525732254580904) (lf 14899634270) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195163) (lf 122055320911886) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110511187370119) (lf 3277151) (lf 8560226083593100328986) (lf 110511187370119)) (node (lf 129754989961356) (lf 123156980039726) (lf 129754989961356) (lf 129754989961356)) (node (lf 5302181903) (lf 1117010369560117334) (lf 5302181903) (lf 5302181903)) (node (lf 111225898279995991999184944) (lf 7674539163777948139528) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 954862087519273092) (lf 13087653934) (lf 15570108452) (lf 954862087519273092)) (node (lf 516135) (lf 16643981424) (lf 516135) (lf 516135)) (node (lf 105785658228184424664186958) (lf 806232303625043980) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523849851) (lf 8707502790911056789516) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 837764098019508268) (lf 140753058660456) (lf 1302559)) (node (lf 68723839311917) (lf 9298023790048298139676) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081112293) (lf 12013797408) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889525345) (lf 8560226075896518934540) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 29140078370853) (lf 139647305891952) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421873) (lf 963886880033259564) (lf 106115691421873) (lf 106115691421873)) (node (lf 68726792478821) (lf 1044933531652653104) (lf 68726792478821) (lf 68726792478821)) (node (lf 3440943) (lf 8781496933888400261134) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 87971265249306) (lf 1204357)) (node (lf 8486285992611741450374) (lf 14228357148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602263833815416992) (lf 7084387492795500675124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1135037413527748780) (lf 1062963873282097232) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1206988890263601156) (lf 3309935) (lf 96767761055776) (lf 1206988890263601156)) (node (lf 8781505959783715618958) (lf 136351925076026) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 1144037459111051360) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 1062924286098178056) (lf 1859795) (lf 1859795))) (node (node (lf 3825410057) (lf 1138800) (lf 999913472794427428) (lf 3825410057)) (node (lf 8120639541) (lf 9298167903037351002136) (lf 8120639541) (lf 8120639541)) (node (lf 6510338129) (lf 1112518859728715788) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419772) (lf 7674566187574735667212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421577519247) (lf 1035935129564659776) (lf 8707908134668730171440) (lf 87421577519247)) (node (lf 139101174472885) (lf 9372062967922403770396) (lf 139101174472885) (lf 139101174472885)) (node (lf 1108016365787996326) (lf 98418102239268) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 1157564759124410560) (lf 7674539167076483022862) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 96767358402586) (lf 2483101701)) (node (lf 101716705222793) (lf 98967321215016) (lf 101716705222793) (lf 101716705222793)) (node (lf 127557309112456) (lf 1135023667215827008) (lf 127557309112456) (lf 127557309112456)) (node (lf 140203773485231) (lf 5903588682303826657288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 3539321) (lf 8191201133424225517600) (lf 96217938911367)) (node (lf 97318524526761) (lf 15436677222) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967193) (lf 630578718045208584) (lf 8120967193) (lf 8120967193)) (node (lf 16980549845) (lf 8781442887394336833544) (lf 16980549845) (lf 16980549845))) (node (node (lf 120407194837147) (lf 109961632899100) (lf 127555160834096) (lf 120407194837147)) (node (lf 16711622809) (lf 9297915703657241051164) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490641) (lf 1112503466699915278) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457138711704186634616894) (lf 96766418878476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53330676293663) (lf 138552693776508) (lf 1062963868517138502) (lf 53330676293663)) (node (lf 8523358271) (lf 1117002670025932840) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659657) (lf 135805658841124) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195149) (lf 792711602964299790) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 846761397039104026) (lf 11208302727)) (node (lf 33538124849165) (lf 14228488236) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 1117010368754810966) (lf 1925259) (lf 1925259)) (node (lf 62129856716849) (lf 6493893499862860808200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537345157) (lf 3211649) (lf 8707863089876363362336) (lf 10537345157)) (node (lf 1532083) (lf 138552827412566) (lf 1532083) (lf 1532083)) (node (lf 8389353501) (lf 98415418064904) (lf 8389353501) (lf 8389353501)) (node (lf 8658034793) (lf 9445777875628221857800) (lf 8658034793) (lf 8658034793))) (node (node (lf 4093878285) (lf 878296496611885096) (lf 17180917830) (lf 4093878285)) (node (lf 35738222026781) (lf 6862999529118679597084) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772475619) (lf 84667093377050) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841393) (lf 846753700457709580) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 106113677893785) (lf 1035953265466703883) (lf 8707908152260916215888) (lf 106113677893785)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 15839158380) (lf 7449976939) (lf 7449976939)) (node (lf 3178785) (lf 140747018862606) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110512261243017) (lf 3391845) (lf 8560289133987883630618) (lf 110512261243017)) (node (lf 61026049777679) (lf 105565196386356) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 125358553563236) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 8781343808202534502408) (lf 974965) (lf 974965))) (node (node (lf 5838725143) (lf 13087752250) (lf 96761721258020) (lf 5838725143)) (node (lf 1515687) (lf 139654620758136) (lf 1515687) (lf 1515687)) (node (lf 123710025195679) (lf 135799081566220) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114833147) (lf 693631310845132812) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165839) (lf 94567329038380) (lf 846773491667009584) (lf 52229017165839)) (node (lf 68723570810909) (lf 1135017067730141212) (lf 68723570810909) (lf 68723570810909)) (node (lf 134155989721314) (lf 846775146974248992) (lf 134155989721314) (lf 134155989721314)) (node (lf 70926621089857) (lf 8560289126291302236172) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 88255274378863047984037892) (lf 92369177608216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 1117009267364134956) (lf 141300197744817) (lf 141300197744817)) (node (lf 68727060930605) (lf 1153019922709741616) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326257) (lf 1044913185855422478) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8560009910810986151962) (lf 1204359)) (node (lf 26940786647049) (lf 136349911810076) (lf 26940786647049) (lf 26940786647049)) (node (lf 2654212) (lf 1135017069340753972) (lf 2654212) (lf 2654212)) (node (lf 62129856929839) (lf 1112519963803762768) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 774704907278172292) (lf 3482023) (lf 122056528871456) (lf 774704907278172292)) (node (lf 62125695688749) (lf 14228652096) (lf 62125695688749) (lf 62125695688749)) (node (lf 16376307922) (lf 9298194966416557129828) (lf 16376307922) (lf 16376307922)) (node (lf 2007157) (lf 103363220307976) (lf 2007157) (lf 2007157))) (node (node (lf 10805780617) (lf 16912572540) (lf 1153035862406725668) (lf 10805780617)) (node (lf 3825541145) (lf 9372062965723380514840) (lf 3825541145) (lf 3825541145)) (node (lf 53332689952801) (lf 1153057303689166860) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719037) (lf 8781370831999322030092) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218043535) (lf 1135014321366990912) (lf 9445804919216218685488) (lf 122606218043535)) (node (lf 103915996946589) (lf 116558836662302) (lf 103915996946589) (lf 103915996946589)) (node (lf 66527500755045) (lf 16576462884) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162371) (lf 9445426598155821203470) (lf 3162371) (lf 3162371)))) (node (node (node (lf 303109) (lf 3244363) (lf 122056126218266) (lf 303109)) (node (lf 828759099802173576) (lf 14228455464) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 647179) (lf 9150593972437638709312) (lf 647179) (lf 647179)) (node (lf 139654017663150) (lf 6936606350433440595976) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 95668115988618) (lf 3391869) (lf 9445579730438756728864) (lf 95668115988618)) (node (lf 864788446912544936) (lf 17047289982) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 189124053827608) (lf 639585921863368712) (lf 189124053827608) (lf 189124053827608)) (node (lf 16443416757) (lf 936823494653034504) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618171440365453450) (lf 85771236016156) (lf 12617039932) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 6862963500321660567580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668560) (lf 1062927585371848718) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358887647) (lf 122055186694156) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625612834976808796184) (lf 1035945575126450262) (lf 1062971565098647622) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 1144030864859971624) (lf 4228243487) (lf 4228243487)) (node (lf 128108608430249) (lf 16577331248) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326221) (lf 999877188910350350) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3195229) (lf 8781496940485470027802) (lf 1122313)) (node (lf 103915728511117) (lf 11543642156) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 125357748256868) (lf 15906480269) (lf 15906480269)) (node (lf 70926084186193) (lf 8190993954647226564616) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14295670937) (lf 10470121500) (lf 9445777888822361391136) (lf 14295670937)) (node (lf 11363464596172608782372) (lf 139653010145376) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1567320846489042972) (lf 1112511162878771208) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 136905641238713) (lf 639588115316588556) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361549) (lf 1026927928699289640) (lf 130855843250256) (lf 10537361549)) (node (lf 68723570860085) (lf 7084387479601361141788) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 1112511164086730778) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808609) (lf 8781496932788888633356) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 864779649745649816) (lf 1135032463510175844) (lf 9445795929609149972560) (lf 864779649745649816)) (node (lf 35738221944865) (lf 9297996777246626889772) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 16577839214) (lf 15906726115) (lf 15906726115)) (node (lf 3227941) (lf 8191147080333092323342) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7379454317793297612932) (lf 3424615) (lf 8781695098869074690074) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 125356405981236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271053890756686) (lf 136353669906544) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023669) (lf 7674566185375712411656) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 1638539) (lf 1071953475719790628) (lf 14429659287)) (node (lf 1466535) (lf 8264952076524132401176) (lf 1466535) (lf 1466535)) (node (lf 140202699612319) (lf 1112485874379390988) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816747) (lf 693631313126834188) (lf 17114816747) (lf 17114816747))) (node (node (lf 52231030431759) (lf 878304193998700596) (lf 999895880608301104) (lf 52231030431759)) (node (lf 95509714830349899516968988) (lf 8265105201110486532124) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 61029942616135) (lf 936836688792412192) (lf 61029942616135) (lf 61029942616135)) (node (lf 116061638501487749844697152) (lf 8707908114877520871436) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 3154452519) (lf 123155503644696) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 8486511174787770613804) (lf 106115557105825) (lf 106115557105825)) (node (lf 13429788193594314407980) (lf 135803645329478) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522869) (lf 8191291195521168441358) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 8707863079980758712334) (lf 90119)) (node (lf 11342766215) (lf 86871887822876) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 9371810776238875213870) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104127639725) (lf 129754385449030) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 122891) (lf 3195245) (lf 87965628137504) (lf 122891)) (node (lf 131403519221903) (lf 139650057355316) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329734856) (lf 1144052858045317244) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056439) (lf 9445453616455050592264) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 14362894422) (lf 1071960072789655588) (lf 14429642887)) (node (lf 1368215) (lf 963886878691082264) (lf 1368215) (lf 1368215)) (node (lf 1144037465621446814) (lf 999897532962947084) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9372081034554964132026) (lf 8781343810401557757964) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014166282395) (lf 1144021519816441908) (lf 8191291214212866113584) (lf 105014166282395)) (node (lf 103916399665325) (lf 8486529180390187106332) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214755541699262988326) (lf 1044923082466983968) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969537) (lf 9445804899425009385484) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597579) (lf 3260741) (lf 846761396367818778) (lf 1597579)) (node (lf 89464347790445215167578120) (lf 105563719991326) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1468229558850871302) (lf 1117009268303659066) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 61030076833839) (lf 1153049059969204328) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1171471) (lf 3539315) (lf 792721500045443104) (lf 1171471)) (node (lf 62125695672361) (lf 12885819456) (lf 62125695672361) (lf 62125695672361)) (node (lf 135254830145746) (lf 1117019159479058534) (lf 135254830145746) (lf 135254830145746)) (node (lf 8389566517) (lf 129751499767816) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 878307490654584856) (lf 1071986461069115428) (lf 1269787)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 8657838161) (lf 78073311821838) (lf 8657838161) (lf 8657838161)) (node (lf 1153060609606910140) (lf 76970511859724) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8191210140627843104910) (lf 139651400097918) (lf 1071960072789737532) (lf 8191210140627843104910)) (node (lf 9298023808194401697964) (lf 954865386858692648) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66528037642341) (lf 127555362160676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 720654010402734094) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 6936768489915630878746) (lf 1006706695)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 1135012667536048192) (lf 1794253) (lf 1794253)) (node (lf 62129856946257) (lf 8707493781512778776584) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1728659) (lf 3359103) (lf 1153009474127577120) (lf 1728659)) (node (lf 105564995944616) (lf 1736816) (lf 105564995944616) (lf 105564995944616)) (node (lf 6376087579) (lf 135798813130760) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 1152996279988043784) (lf 974951) (lf 974951))) (node (node (lf 2214830107) (lf 86870747643934) (lf 130854501072956) (lf 2214830107)) (node (lf 1126004373065261234) (lf 774704905331245084) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589553824) (lf 135800021090330) (lf 140752589553824) (lf 140752589553824)) (node (lf 9445881521099734106334) (lf 6936768482219049484300) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756967207516209176) (lf 123154631360608) (lf 1071986461069115462) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 9150611973642008690728) (lf 12953575583) (lf 12953575583)) (node (lf 1117020816129425608) (lf 13959299123) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293455) (lf 103363622961166) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188972293469052934) (lf 3162463) (lf 1071941381092065306) (lf 1188972293469052934)) (node (lf 129754989985965) (lf 102266258800686) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436465167) (lf 138551887888496) (lf 5436465167) (lf 5436465167)) (node (lf 62129454063665) (lf 6493947543058389352456) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087519273106) (lf 13087604776) (lf 573476) (lf 954862087519273106)) (node (lf 16443220149) (lf 15435956326) (lf 16443220149) (lf 16443220149)) (node (lf 53332690001951) (lf 806229005090111500) (lf 53332690001951) (lf 53332690001951)) (node (lf 1121531563521933496) (lf 7674485122781442850828) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914654638221) (lf 1144021519011135528) (lf 140752387571806) (lf 103914654638221)) (node (lf 35738221977629) (lf 8265006121918684200988) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 98417028399136) (lf 7852564517) (lf 7852564517)) (node (lf 70926889590897) (lf 1071933684510670860) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1008911880453062808) (lf 136348770959472) (lf 9445795942803289505896) (lf 1008911880453062808)) (node (lf 96718788228421268288241712) (lf 1026930677746794540) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 135801497763888) (lf 1941613) (lf 1941613)) (node (lf 3457321) (lf 8191201123528620867598) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 9518673074317735018500) (lf 3522875) (lf 9445795893325266255886) (lf 9518673074317735018500)) (node (lf 11745419399) (lf 102265050841116) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545760) (lf 9298167915131978907694) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1067481769849749676) (lf 999913478498795600) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269899) (lf 3342701) (lf 1062937480237711392) (lf 1269899)) (node (lf 1071961176731410598) (lf 125356808634426) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1522266157846519826) (lf 9150612004428334268512) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 2056419) (lf 74771488604168) (lf 2056419) (lf 2056419))) (node (node (lf 1677910025) (lf 15302418532) (lf 129749620408356) (lf 1677910025)) (node (lf 1515577) (lf 963853890657894424) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 1062926485121556492) (lf 6510338129) (lf 6510338129)) (node (lf 8658067517) (lf 6493974566855176880140) (lf 8658067517) (lf 8658067517))) (node (node (lf 105014166282383) (lf 963877535526600768) (lf 8560289146082511536176) (lf 105014166282383)) (node (lf 139100906021021) (lf 1134992876326748188) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108016365787996386) (lf 1112519960582537248) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141304224555201) (lf 6493947546356924235790) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1044919782924910618) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 138549069316126) (lf 97318121824393) (lf 97318121824393)) (node (lf 13960290440) (lf 109964048597056) (lf 13960290440) (lf 13960290440)) (node (lf 110620845065368920025317422) (lf 1153057310265835630) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105863866925062) (lf 3424633) (lf 8707655924293503942688) (lf 9961593105863866925062)) (node (lf 11216124826914795126824) (lf 1736904) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967255) (lf 9372081032898448162936) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 7674638242969750470664) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957988797898440714) (lf 711654512359882780) (lf 11811733552) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 8486258964412544385052) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 846775145766289422) (lf 6510223393) (lf 6510223393)) (node (lf 70927023726687) (lf 1062926485121433612) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342749213) (lf 14228676720) (lf 8781695117560772362300) (lf 35736342749213)) (node (lf 1564735) (lf 1026930677478359080) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040680) (lf 129750358917156) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227913) (lf 8707583856803861233678) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 8560081968405024210970) (lf 4765048839)) (node (lf 33538393350157) (lf 102266124582956) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 125358554284132) (lf 1925315) (lf 1925315)) (node (lf 62129856913457) (lf 5903597689503081414664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147957907) (lf 3473791) (lf 8781587015776552484896) (lf 12147957907)) (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 1112485874110955528) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 8707863076682223829000) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477261) (lf 1134993976845107230) (lf 15570108486) (lf 33537319477261)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 792718200235491354) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 8560081960708442816524) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 8707863116264642429008) (lf 106113677910169)) (node (lf 17114325179) (lf 9371981909726180720680) (lf 17114325179) (lf 17114325179)) (node (lf 1117020816129196200) (lf 16577708126) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277083) (lf 127552879132686) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 8707800036183045177370) (lf 110512261111943)) (node (lf 1062952877965025420) (lf 11677859886) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449862223) (lf 1026943874570682464) (lf 7449862223) (lf 7449862223)) (node (lf 111225344864161882050265136) (lf 8191047997842755108872) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1237015) (lf 12080734260) (lf 15838576676) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 16912449648) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 720652914179440652) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615723) (lf 8781289767206029213708) (lf 8389615723) (lf 8389615723))) (node (node (lf 18144022454287) (lf 878307491996762156) (lf 130857722298476) (lf 18144022454287)) (node (lf 68723839311901) (lf 1008916278163537948) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008067021611234) (lf 16577200160) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889525313) (lf 8707800028486463782924) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 55528357437477) (lf 139651063988336) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421857) (lf 1008922876307046444) (lf 106115691421857) (lf 106115691421857)) (node (lf 68726792478765) (lf 1112516663121346608) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211569) (lf 9445579720543152078862) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 6936696432321592819738) (lf 1335429)) (node (lf 1384489) (lf 123155772080156) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 900822192135553076) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1062963869255565392) (lf 1957999) (lf 1957999))) (node (node (lf 1206988891270258698) (lf 3375473) (lf 103364830920736) (lf 1206988891270258698)) (node (lf 1071961176664227982) (lf 138550948364346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1071931485487136776) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 1597552) (lf 1044949469739221028) (lf 10805780631)) (node (lf 4362543145) (lf 9371954879332323426328) (lf 4362543145) (lf 4362543145)) (node (lf 8657838175) (lf 1071955127001006092) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768237) (lf 8191075021639542636556) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606218076311) (lf 107215269527616) (lf 8781695110963702595632) (lf 122606218076311)) (node (lf 106115557073053) (lf 9372080982320913285148) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108016365720846502) (lf 103366105989156) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1157564759124213952) (lf 8559982882616152113166) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 73733) (lf 3342663) (lf 103364428267546) (lf 73733)) (node (lf 128105521225897) (lf 102265856147496) (lf 128105521225897) (lf 128105521225897)) (node (lf 127557309112456) (lf 1144030866470584384) (lf 127557309112456) (lf 127557309112456)) (node (lf 140203773452463) (lf 630578717038575624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 3187075) (lf 8560136014899087638560) (lf 783713206178758790)) (node (lf 106114751783085) (lf 1638512) (lf 106114751783085) (lf 106114751783085)) (node (lf 189124053827670) (lf 630578722608611336) (lf 189124053827670) (lf 189124053827670)) (node (lf 16980549813) (lf 846751501434454024) (lf 16980549813) (lf 16980549813))) (node (node (lf 6862900449933387776138) (lf 116558702665756) (lf 129754184122416) (lf 6862900449933387776138)) (node (lf 9150449853405299277976) (lf 9371702679952213475356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025113761) (lf 999897533097164814) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358985967) (lf 103363488743436) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 35736342732825) (lf 1008923970718318603) (lf 1071971067906097222) (lf 35736342732825)) (node (lf 4228341807) (lf 1035944473802883112) (lf 4228341807) (lf 4228341807)) (node (lf 128108608659625) (lf 140749501890596) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244301) (lf 846754799298052110) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3227993) (lf 8191201130125690634266) (lf 10134610055)) (node (lf 59927477723173) (lf 117659287601196) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053962173263921290) (lf 1026943873765376096) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 70926084186217) (lf 6936615357632695353352) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12147990681) (lf 3309953) (lf 8781650066171335786528) (lf 12147990681)) (node (lf 1466531) (lf 15033303136) (lf 1466531) (lf 1466531)) (node (lf 8389402653) (lf 135798813409288) (lf 8389402653) (lf 8389402653)) (node (lf 8121032761) (lf 8781713103371979554824) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805813403) (lf 783718703467708456) (lf 122059750096976) (lf 10805813403)) (node (lf 68723839311931) (lf 7084360458003596869660) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 98416626024474) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 8191201122429109239820) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863938201) (lf 1035953271707844708) (lf 8781695128555888640080) (lf 123705863938201)) (node (lf 9371810785588751483038) (lf 9297969755648862617644) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449960547) (lf 16577822828) (lf 7449960547) (lf 7449960547)) (node (lf 3211553) (lf 6936768483318561112078) (lf 3211553) (lf 3211553)))) (node (node (node (lf 756688309476966532) (lf 3457381) (lf 8707863086577828479002) (lf 756688309476966532)) (node (lf 61027123585039) (lf 13423247412) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513271053890756686) (lf 126458065191014) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1007733) (lf 720650709586149384) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 12886040640) (lf 936845484885409828) (lf 10268893331)) (node (lf 1515671) (lf 139654889193596) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 12013633548) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599019) (lf 84671790792716) (lf 16980599019) (lf 16980599019))) (node (node (lf 52228882915351) (lf 107213927350316) (lf 8191201142220318539824) (lf 52228882915351)) (node (lf 68723570745373) (lf 116558702444572) (lf 68723570745373) (lf 68723570745373)) (node (lf 134156258156770) (lf 1112492472791433248) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926620958785) (lf 8707863078881247084556) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274414891845003001860) (lf 98966247473176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744801) (lf 1135023665873649708) (lf 141300197744801) (lf 141300197744801)) (node (lf 68726792429613) (lf 103358791122995) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391797) (lf 1062927584633339918) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8707583863400931000346) (lf 1335431)) (node (lf 57727649128485) (lf 138548935098396) (lf 57727649128485) (lf 57727649128485)) (node (lf 21744091140) (lf 9298023806540972556346) (lf 21744091140) (lf 21744091140)) (node (lf 69826572574823) (lf 1062971569863491678) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918820095354028164) (lf 3539313) (lf 127554087092256) (lf 918820095354028164)) (node (lf 35737416622121) (lf 117660629778496) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 9371981942711529554020) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 9127378952) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 16913031292) (lf 1044957166320730148) (lf 12416458905)) (node (lf 8120639529) (lf 9372080980121890029592) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329633) (lf 806229005224329230) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224653501) (lf 9445453618654073847820) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365592719) (lf 1144019867797536832) (lf 936852081955356732) (lf 122608365592719)) (node (lf 139100905971885) (lf 1135023664934125598) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273498665) (lf 114361222430756) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227907) (lf 720654008121032718) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 127553684439066) (lf 9463472261)) (node (lf 1044936280432255142) (lf 123156577386536) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 876635) (lf 9298167925027583557696) (lf 876635) (lf 876635)) (node (lf 139654017630382) (lf 630578719320277000) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 783713206178758790) (lf 3416479) (lf 936836688792567840) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 14363033686) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 806229004821676040) (lf 1794139) (lf 1794139)) (node (lf 9298276040562678857908) (lf 999873890375745544) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043618172539877081226) (lf 107212853608476) (lf 114361826410556) (lf 8043618172539877081226)) (node (lf 11585104751532957909018) (lf 7084324429206577840156) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709957996704) (lf 1071955127135223822) (lf 123709957996704) (lf 123709957996704)) (node (lf 141304358887615) (lf 127552744914956) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756950164884652056) (lf 117655261069323) (lf 1071978764487606342) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 9150593959243499175976) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899593) (lf 12617932860) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162383) (lf 1044913185855143950) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 936833390257684506) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 136350985551916) (lf 130304812916909) (lf 130304812916909)) (node (lf 129756332400780) (lf 1117018065336205412) (lf 129756332400780) (lf 129756332400780)) (node (lf 70926084186161) (lf 8707502788712033533960) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14295474309) (lf 13087506460) (lf 8781713116566119088160) (lf 14295474309)) (node (lf 93091568025198314593337380) (lf 126459138850916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 191323345469468) (lf 1062947927477813256) (lf 191323345469468) (lf 191323345469468)) (node (lf 141303956185273) (lf 78074720927756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12684861595) (lf 1035935127954047016) (lf 140751448047696) (lf 12684861595)) (node (lf 33539064438813) (lf 900822190524940316) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930430971941) (lf 1112516661644951578) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808577) (lf 936825693676290060) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1008894837821505688) (lf 1144039662764933220) (lf 8707908159957497610334) (lf 1008894837821505688)) (node (lf 70922862567473) (lf 864785693971841068) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 17181335680) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 8560081961807954444302) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294652502150) (lf 3457383) (lf 8781713113267584204826) (lf 900812294652502150)) (node (lf 97318524477583) (lf 126455917625396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756686) (lf 138552693194864) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056437) (lf 8191075019440519381000) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 1638595) (lf 103358791122980) (lf 10671546515)) (node (lf 1466519) (lf 8265006119719660945432) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 1112492471449255948) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816731) (lf 7674539165976971395084) (lf 17114816731) (lf 17114816731))) (node (node (lf 86441664369572614550798358) (lf 878307492533633076) (lf 1044931877553094704) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 9371909845535072895004) (lf 106115557187765) (lf 106115557187765)) (node (lf 61029942616103) (lf 936847139521822752) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304359002361) (lf 8781695091172493295628) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6912548903) (lf 125354526933016) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 9371954890327439704108) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788191944845590572) (lf 122052099489843) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359031) (lf 8560226076996030562318) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c0d988e1078e068408284b11209250e97d88dc835b020c0d5890911ee1dc401292bf037606e446c92f111b9020e04192ed11ed020e97b92e5227606ac20892ff08260c141e48083035a248446e8753250a246435786e4835b06b446c4083a5f64bfc97b92e50356104c1e4810b08224bb428581c70fae22e43da894302de022c0478ef9010600ec0494943a2761c24046870b1fc24c044a1875512794c0622a844b072e184297fd2e522760cbc19692f725ce246446c8753124213dc97ec4b312094bde97b88e0a5cb4bb497288f6a5f7023c045814702a23be2972c7910f121d4497b81ab011e022c4708921122a246497286c507821bb434f8735118e232c46488bf1176202c97d816b252a23744798363067b0b34094833ca5f70d3c38a85f511d20e5c1c088dd11e6051c97cc2cd06794bde97681ab011e02340d184f925ee241447b83c70f22068448c80f90966236297bc1ab25da4b4c47b52f5811e0234979c2f705e60682969c08f011a4b4a976c1ab25e644ec3ac92ed254e2482976d2ed11c14bce3a892ed0356023c045808d11c24a9c0d184e312421b1437692f3076a1cd446c88c7036e0c6446488dd102e05ac1a783e6a5e7248437686c5011e06ac04681a309c603e40d083af079a23cc9788735059a0d5c46e88cb117e202c0a3833ca5e3023c04680f903420ebc0d184e312424b6c36286ed0e6a205c977c8c9118d4bb61ec816d25d74af4957890181b22402974c8e125cf023c04692e5209a05bc7ee52e5811e02340b881751f1d4b8e36483330dc54b86263817902554b7e1818412a5bb076420852db811e023407c80d7034223bc1e683c711e647bc47b52d98f82208e45c8822a5af499420f52d587a60a32969c3c708260bdc0d052d1a4021eca967c03b258e024a92bc5c524ad4b3625a88d8a597124425552c9812a4b1e20e92c58f7a205441552c387a20a3418381a0a58320c445487c29617219c45b8842903b4a9c47044ff903a207c46240258356023c01380250026006c04692bf034613fc1ea81a1161624240dd88d8a57f23840da8908a57b23840d888d8a57722c43fc48099192202295cc205051a0bcc11f52b787a20a32957c8dd255e238295ac8f712321d7c49052a58412164a946c56b0d35483e0d382e093e71b24199928c93cf1b2494649cb93ce27cc3b089ca93db1a44392499987a618ea4c8c9911331271e4e387730eba27b24cfc22505de483c3f049919322267a3fec3cf25491e9e3d387fc85c30b2c17052b391ee1dd448a52b18d961bd43a352af835e23da945c1d9011e022c94552ad811e022c011801301ca03a41d0816aa55724743b588f6a5534a7c11547e7913a1f9a953c08f011a13ec0d152a5811e0b54380834c93a33c340a38ef6933f267c3bb89d0a547206c457c8b1115d4a863598724938f271c3ad89d093231d743af8990a52b023c16a9294a53f1f9c44e88b2834f1fdc45641a383460c0c0d3529d8f6a4a6e45c87d6a5331adc39252978f4e207294ac3c3068921fe44e887ea5271b2435883290dc54a462a78592a51f20643fbc8bf0fed1ffe380874a8f531ea43ff82ee8fcb22c43f24879919221e2946c6ab0dc5226e44e889aa5170e6c0b552898d260c32943c58d06194a160118013072603a2941c6cb07a61d2c3a6869305020c32940c25f0e4949fe16982e8a4fb438c89b82591e6949ee12d912ca4f30edc93bc6f106770b3419d472b90f223243f042938dea1d22148c29106020a4a393c72b0cfe1c9a93ac2d50df60d2a939c6c90d5a493a938c6b30e521a3c2b8524b85aa0d122bcc6b50e5115ce364924a882b15cc340857888231054179841099530bcc1808242988b31146548759195549be3c483c90e9549b60b1926b8116010c04f5269824a064c1864405880a0fd41864883905216bc3d1c7a31105499e9209265911220964548824a4c70c042065261865e1ba292fc4bd10ab208c45c8854a4bb09ec177925b8fda22c440152598d92495e19986e8933327cc4e58765133149562ae86571941494e195833103c9494633f86910939091610485948483090417a8244a49f0ccc3734b0b81f203dc2818453005d2c265848b0aa49b0cd4374524b866a1b9a584cb09160f12bc5835249811a02ea923c2110a9e1642922c6ad0dc1490e01c824b012a0abc3da88b90fdd47f604591fca483157491fc037083d48f604a87a18f6e1e84412841ea47715742fd52398646103a91bc09709ba48d63dc923391262182918c565007a107a917c20d041618ea916c0350442018a915c5db08ad48a608e80e2a44f20a43efc86f0fbd4896264869aa447176c30752218096487e13980aea43b133422b4095810a025290dc03d043a48660248062a42f1aac37240af810e02ba00bc01f002e485611c807aa4270cc411f48a1917e2282416c8b71059484632485faa41f23243ff520d84e20b02905c04b015d482622c848881ab0f5437a80d4a40f1ecc902c8b70f7d480e08d830ca40322dc3e551ff911a21bc3dd51fd88b602823eec8a90fb9035636584fb0f021d2a066c0cd01aa00ba8fdc6cd04120c32653c6cb0c6e2f46108859697972f4465385a917952f462cd859f17a147e62cd8c64a3ef08242c851f58b3615242b451f381fa12a28f8c23704620c328f7c31106a20f9a8f6c5490b09) (ReplayFast.packedGroup 6 0x4c7e85f814520bd4c5605c8011013d4c4e89e932f08761fb4445889310c210e426f50c7a65e431c1ee92f188761fb404692eda666221a863ce0b011a1fe485f90c3262a116c1288887017a22e413887ef05620f7c86390198a6a122a705d2ed1c1642cc0a88f549c170234978819b1c1640640a48f12a5e305040aa8f13263a382a976c43d08763b0c8d28f5504a64bc2761c08d08764c6c97683dd262605b47618f650bfa221c45c87d70fde06f4158827102264c7c71f4ec3a6364bb41ee808d087a10ec04b87bb0f6a21bc45c888d0fe61f5c2fe82b1037a09c40898ec3263f014405d5313a6264c6e128824f1ec94c4e046843d08764c4c45c87ef25da0f741588271017e014498d8e3f25e23b0a98dcf3926524c92976c43d262a4bb47895317902a1ef23fcc7f908ce3f226fcc43d263d1fe66fc84630ff206448a647f99bf24cc4231843b0ff246848d290b3033617f482a888b112621840a384390a5213728d4c05124911f6644987d89c17053c0a28efc8ff34264998843b0ff21fb2401c8b910b91fe6445889310c2382a3f6c5fd22a119d633a88b10fda09f233ac8030ff20bbc33a82e29bf3119c232933108c610ec21c93271bf23fe47fb8ff31ff63f9439e85fd1116224c4308e0b1f4e14e428284cd1f26053429084dc9c1710e499d4df988ca4cc499384630876023470591a1235246946fc93170bfa222c4498861263642cc29c9344a637118c8d084390a5213740a08147263a4152705c08d08ca4cc4993846326364cac7058ebf1d8a335c76385390e7a4d162828507099202e499cc0570955382e23193391c16453299cc72715dd382e23293312636023429c93390172016402b8e0b0e7a4d0e28293418a0e132499fc6cf09554cf634287289c17383470583f702c6078a99cd15126523ce298dd099266210ec21c93390a524c6a99dc52926594ce62fe852902a64cde4459335a4661372999c8b90fde0ac413880bca60310f421d9300a66344f4997c25122a14c860459320a65b054c26e532b811a4c82993c43b264e17f444388b9108a4c8a994c03326194c9e293931aa64b023498988b90fde0ac41598271017e0144761821d221d4c8e2968480a6270234989932180a202e298fc14f012d4c6e2338ff7011a469423191bd263605040a69065263b03142668138a63710e426e88611126212424053198f7a20544268480a62f46a439e91a6a62b10ec86190b304a217f2989c7b5110e10ec2fe8ec31eca4c460198094a61f120415992db10954c3621d92f6a6171b3c3658508a613111c983c6cf0d961402893c55d0ac2449a982c2fd0d2e1642441c883083d4c0e0198062a603430c97a8f128f9f224c3e752ff8e7a141297ec28d0c814bee10f9242a5ef4b9404a52f58e26096c0aa92f18bfa4bb68ff8096a5d74ad443143f787ee101c18652e9888a112c973c2d905ae00ba972d1ff0bf94b6e43787f2a5a7213443284790872136a966c5210a4614348e9407d8476048403e52c38316063c18652bf83fe47b295ec52909014ad6437888ca5670cc409252ab88a2140a953c10109511ffe36583cf0ffd1d2e365874a85d30b541c382e8a52b1bb436287550c461cca1a2c2d506891efe3df88b70f554a2e0a58f0ea4af4aac48c5047808e3f5e04a87b511721eb403048419082110a4c8c479129f10744a1c8231089248601d88e1812a11e446cc7bd102a21321a2c3cd0689231e1e4840c8dcb1b2437240838106247446c81d903b6074c46388e111ba023c49088f3025240d2490c0130046250a46cc92111b244ec4a7890892db0e44071494f8a4e44c24a1c37f01c524ce3649256926322a43d749218896122c04188d9123a14dc89d88c7122a0fec3aa876712422464365926f0cfe1b92374c6c90dd12416482893306c224c2482c36306ee25b246cc08308024a54045891d11e6231c48281cb11b20d8413288e891b3238420088c708a6023c04690471fae23640bc891922ee1e1c28249059212247426b88dc91b310044638909252a23cc09488dd03aa4b32463d29511e6023c0ec81d311ba23841b18129208d06ee14682110c71020e01290948037004c00d832d065601da012c083123a250c01281ab073610440dd802503561e0c0d689048377020c48e81bb004a06ac3c792d311c106ee4a192e7004a020c0dd81ab035a24741cd8783082106ee0128083251624720d6c4530a0a06b428040258106009448e41b99172221a012c0250356253c97a88c7132206ac047808d08a6068c280810503420f341d784e3121223dc49088f3037206ec36286f311ba236439a88d3252e4b6a4c8c751242e2642463c083123a231c4a7808f035602340d184f925ea0094953913b0f16246497e88d8a54f1d4495a92178d92485a463c0251242253c0d5808f011a03e40d083cd11e61bcc3628083123a0ebc18281a309c64a9c39a88c725f6232446e881725b54a9e3a881b325694a16047808d2585253e97588f692034a3c1704025a50a020c012894f123a1e04480494f83560094953808325661e0429a92e7129d4ace041891d22761b2c0d992b312314a1601281ab254e4af447b49018356151a0d9c335242d06b6047808d078e04140d04025804a23da041c083121206b448081b311b124064808942920b06ac047808d03464ba20d9c08d0356)) (q (ReplayFast.packedGroup 6 0x2f7e39e8bdf0a020f1c20586cf020a12ac19793878d061a443948792a70b094414c8b46a70710443938713266d4e061ee825105324e0429a9382a7034e049be538388220f74128829917bd38d61288e13018201a42368299270638d45a3c19b168d4e0e21e843b25ea3b6a71ac25105324cac71a937f8a6a4e0271ac43d08764dfc97a8e34a7031cf428284cd168f05ac5a3537f84a20a6420887270e264ca478f83df266f09ac5f04e1380d211ac8b7846b087610e41288e132145070629281c09c271c4c2fe8e1311154c7621d8439261a142c98dc7130ce94c3622d848aa4b70f741584e139126218498d40c180d21184060913e9733148c26e488783224bb2060c06908da11840608fca8fdf04740ef40c1818201a423484611c2601a423484612656455c750806908c211ac8ae8b9900d2118466c808d017a09c421d82b10fde22e4443915b1c331c4c2fe4b99811a2e6406080b90022007498680bd051601a42308cd900ae01641ef925b1c314bb604680b900ae14e439e934126ad496e92582710876496c97685fc9c33023405c80571c32477429c873d26ae141c26484aaa5db0f7c1ec888711721fbc15782231b96457c6e49159061a14e439e86df0f31496e1ab8a9290fb22c443e4b99818201a423484611732384e0c89156973301a4046846908c22e645f181551ed52f8e0a08155029a4c7477f47f5902a1fd25ccd32b00d2118421e843b17c601a45cc846119b210f47098f6f012e1eec43787f30566087488c4e1380d22e642308cd908761c4c99485fd110e22e43f782b3043a3ca25ccd32b00d2118421e843b17322f8e72092f51d992e66034846108d210f421d8b9900d203045f1846119b20f7c1ec8e1322b60304034846126523dcc29c873d26ae132c70bc7970e521aac3cc4e1388c21c2438991dd1bf314e439e879699b309448ad4be388d6118421e843b26fe476a408c12100ed1f2e36f830c8ceb4cdc2fe427d8446486202fc11300bd03060348461227e01a4234846122ae01a46fc827d00d22f8c0608e1286fb010c0ae80c501d503060a98e17033605b4128843b0e2617f44428887111622dc45c88930f961f5c3f7881107ba0df41bd846b08da118415882b3037a09c48d4867519b20304736467586260edc0fe82cb021a087433a4e1788da11847e583dd04a2022c21d871325da17f25f1ce1700d109f6034846908c210f421d827d17333dac97a91ce84fb01a42368461087a10ec13e8ee725ea400213ec06908c211b492d83dd08d609f4034846124b623460a9843b0872094438985fd10e7222c3e9c89310c2137a0c0c16b024e1334062930b0a1204fc16a83470d221bac25580ef05ee102c5cc8be307821b14398818111a221cc3e9537fa5ea3dc292dc43d0876433497a8f149c2f118484d4e1388c211b47e54df988c2456a13ece131c2e3dbc1278df90f7621bc3f982b104e24d4c0b6819b24b641ba060c1fd08d611b421e843906f60df41668313076e04ac060827ca6fb10445ef537b887a025a92dc14507ba10f421c824f1bf21eec3d987b510de22dc45c87f30f961f5c15882b3025604b40de81fd076e030418e827d85de496c13e537988d2455a998c73d26614dde39e844708924bfc98f8639031a08441fb53758a4a136a9b9c3e5154d4dc6111811300cd4dbe08981bea6db10e4240936b89b64da64018844a6cf221c45c8844a6631e5c3c9832f0816067c145850508a218f298cc7bd102a213495e52d78f2e4cc431e406980d244f2054c03b26320252034c0a922a1019e034800100cd02a638980a88fe30c0c20547af85661ebc45487f0a47748ec2ae92d6a6cb1ee43ec81c6a6c71b3c9b0c10509554d7e3e588b710414d76102828ea673023498585030172124499c535b90461f5a9acc2d5068d1f6e40a87daa5971b3c965535783224bfa9aac71323694d4e04680bca6a30f740e1534f87ee0c3436f879aa69b09ac59f51b3a65e46dc23791b2a65f119423191be97bf09ac5ef40a9a27a4cbc05447f98a461362054c0a9233e4cec3fc914aa5ff14e497f47458e8a14129a5c6810d1e1ca298fc73d0c792d1e1358b46a6031cf4863c7970a0a1e6437c86ab0e5102a60548141218e022c3fc829926024d2a705c6fb068d1fb620c869a81534cbc863909907ba382c3fc843b0fda45448a585fd08b6221c45c87d71f9202a498f531b8a4a13723f6c3dd08761fb2863d0c7263610f421d91510bfa223443787bb012e3ce29a5c153217d4c360ac930d013d4d26196840aa68f144426e534582420c32986c4470271382e3fc930d1c16452c99dc45b24d94c9e29d848aa61b4c9c8d28f5504a600ec9865333823a01e2998c27107b20ac2993d31b233f0a641358a5c9d87047c18686990955382e04687f9053210ec7618e0b234a467c22d93310bfa222c4498861264e0504978532788724cca705cec30ff20a64705814102a6023485f930188b64bc613380a29c171fe47618e0b087242641ee92f102da4c0422d932711722174999d31309b94c9e22d87d7263f070c989c50b09154c061ee932f087646cc8da85fd110e22e43eb851903854bc684c83dd265e4bc23f6c2b10fde22e444387ec9d8744f476190c782a64c02705c7f91c164c4c0a090c7264a467a863d3130282382c3fc90c703364c7c992c45b24d5) (q (ReplayFast.packedGroup 6 0x267a7f7c4031bf53ebe01d82590aca48f2771c10b02da077a6fdc0531bf53af61f982850589386e2bd85ca9bf70154186499f9bf6039218ed30300c20c744cf4dfb803a01da395c72b0449336620f92650bf52f8e03087b1902a1ec23dec7bd102a213423d4bdf84b24392040c23900ff01fc008808091431c4c26e488d80924c0a0e3c1130a4a071a05ec049168d01a605e8069227d222e177867b11422002034c06908c219848d240bb811a016414480ba910f0c9407147ef832a0c321a3c15d01c5032e01d923c817b01a405e80cb26f201a405e80cb229506068d9846908d64742065c46108c619848de40bd80d20d1c0468181032202e402b8059017a1fbc976853900d2032c2358e1b23b638741fb865b23ae431c29c83f703ca1d0439c830d269e494c19a87290d021acc5e885c88fdf06040348461110e032a0c0c06903020d1a255c16d26410606255818102824bc45cc4181895610e40c0816d0fde142c84d83dd17c6406a3f7c4ab03020a6484d83dd033e1fbc2928aa108160cb419593368fdf12ac3f7829926621c2484d83dd1f5d06060c084ab264222341ee888b1bf63fba445d35511163af2446d321217e2f7c77141818956336414c826b0302066c21ec16b141506063f7873d0956336430b8751053210f41ee8180887b1fbc39e829904d612ac66c8bdf14c210f4285888ca16b08ec186418189c6029c046826b141605ac0cd80bd05160602403c2ef103e201a255c06908c212aa80dc1c310ba1372771cee308c23fbc84d47cd91721f327f7c4611f5f222c7504ee388c20f7484d4dfb88c22f8e389915a887b10f421c92371e292f7e38990cc973305340a9901a96870cac205488d811a14145f184cd099609ac0b585791685222e21c85250fe5217694d885c90c317442e7854f0b2d1fce26e885d022622e43eb81c68ceb10bc2e54347868e118433a47ef80d2032c230846b22b919d68af865f22b512ae3309150868f0d1c8da866923910d1e32f86612371032e06591b508ca471a065c6490cc246da034c06908da0304065834709563b8c22d926d00d211b406583471fd603042558ee308d23f9c22d90191fde1c2c39382991f4a10441f28aaa895701a423680cb068e34bc7f584691fce11ac7f680c1087610e412984ab1f4a14dc7d78fef0e164ca42fe8e571116224c4308b990282052c7c881890fdd12ae129843d0876054404b87bb10de22343f985fd0e121c2c7f785350e7a406422492d6868f032c060806908d611a414c808d0cea05045ef8dfb235a12ac7ab90b50296415c0c280c5017a04e409b828b068d42d6234815121692f7e33a81410196030414c8bdf095605048d892f1811a13340cd92f0a363405c78881471df5405e0a8814b202d467e1298f368ceb032c03484690cea450285ec7ad0f6b22e43da4675818242f422d8675217314dc2454675818242f4065829908b6406420887270cea42e49b991b08ceb19d4623c24d21c919d622d848b0a160a642088675233e311c9b0c3e52291467e38591488ceb10ec21c8674a17b032c79b80cb233e451233ad0bd0ce9467e129919ea17b1c2c85e4faf8a6e406498493771f5d4c764308893104d0d1e2688346a5e304e400e80b89db705540a68f0097bf023429b8191017a02e40ef81e3078a016402b848b0a6e111c9848ec30a05234637f874a81970304065933b053209ac4688bdf14b923461288a5c819701a4236846901963b6c80388d11f553b6e06580c100d211a414c8edb02a605040aa84ab1e2d3b6e065806908d2458c0608edb04a24c7276dc06908d2032c06092f11db609448cf533780a24c560208076a5e34354128931b0a164c3421d843d25ea3c5a76dc3dd011a11a47bb8edb049e4dec02887bb017621bc13887f305610d2616a83cd0691408620582f703493b6e2348f771d9e093c9bd804900661ed445c87ad168f044c03040cb818201a4235846d05322d1c0a09021019612ae22d808b25e1032e0a08ef31db6023c266819b261604e409d801d05b2032c06480bf09560a2c2848743068d4c060a0926a9db7054c0aa8eda9de7054c0aa814d1de540860a0930120424c540a98fb0a62b022c22d819b262940860a9814d20414c060a981551e393ebe39e8faf0d921e627d7c73d26021e5c3cc86ab0e521a4426593610a012d1e0608b4708b60a6480c84111f5e4e0422d90190e4e0a64208933721c20f7c9bf533788b6406439382990822094499b538187ba2a9a99bd33721c20f7c3878c46a66f142c98dc43b08724c6a7d7c0c1168e116c80c829908223ebc99b83dd08b64064393917126ff1c3c5555337853203045a38faf08b64064393841107ba4cda7d7c0c1168e116c80c8727053210447d783df0e1e148c61f53378e262aaa7d7c45b20324292709c68f0bc6164c3204b69955a2a843ae8aa8968f384c060806908da2da45a38eed1f5e093c9bd83dd0f761ef443788150fe62194158827126fe4cdc807537f88721c3c9bec52b09b94cde29a848b08924c7a5a3cb691c26030499b83dd17be030414c8b4705324dfc9be533785323c6c1278b471e36093c14c937f08221c9c87083df0e1e4cda71ac2d506912f7e1278f4096d30a641288e3507ba4e0c0608e131c6a4e049c283dd04a20a6429a8bdf08a2133498f816b07a22da40d082f70815) (ReplayFast.packedGroup 6 0x107442a84b8a16b08cc85a544d88de2002a25c143098e05c4277886910d61f34418812b00121092a21c0b928864922a24c7a10131511e0a888a6a88b06740cf830ca8870f448d24497892e4cfa9e3c513278d5106062813ca87f50ec05e5399817a012423484a5273150f622b813d0e064d62a1dc7ad0f6a4bb2a1cc2f3034950de0b884c7025550d602b805906194cc623593308fdf06643f75433a33e1422a18c54715b550be0908dfa8f8b1f643e2542d8f564814a14542b82320c32a14c47102ea02b2a13c04b08da05bc0a19207815a481c04954258bb64876047921ca8470f3440f542184424862a0fc327024950763d08092a837144426c5419807e027aa0bc45d24d9505622e82610145504e1258094a7d71ac49f55401a802482aa01c4a528055046195823ea81f038c35e80e4a81b0644995540b894a4e7c9fb9402a81302eca03d2c326555016192927ea80711ac2be8422a47b00ec1258561247950063e087b501294ffe2ef85dd0d354ff607180e50d7a49fa9fdc42704e215ec31d53f98e1213629fbc83110bd4fd63d185b0a7e7129421253f18ab6107a9dcc46b27714fbe930863aa7db085c03153eb86521b929f4c0c709354f669ec888c81db109c960920a81cf03b400a80e6a17b092c10e9311217a4c0a9f3c24701294f960198221277e46cc98153e3899e1a6a9f0d1f9050e02ec0c7818b258647c420182c4a7bf06149bf53dd8796207a9edc24b24364f6685e9310a77b4ef498853d7960e01da9eac3d903c94f4e384860aa7a3012431d857b084d4f3e3cd8799279b1bd43a7528d879e1c043a7487f8ada4a3241ec56910ee20f2177c87f05dd4f2e05c805706194e3e239938ea793088c03191b3083904be262812ea78f130426d52038246480a9cfc4c1273d4f1698b8092a7874f0420e53b98ac24ee29e0c82d10414efe2b0841ea77b00ec44693bb83de107a9dcc41f0afa20849dbc82d084d4ed608e8076a76713bc9d8c86d10654ebe35a8724a75b00dc9d5c82508394e3697f873d27194ea639e8500a74f0c3407f8103005d4e9690280ac8f9f1f3c3e280aca7471c2c32f8600a743007403c539f8a1a136a9ced1b3083d4e6e193927ea7331eac4168424a72f004405c53958aca33629c9cdfb00ed4e460b1809ca71f011c90f538d88a218e29c5c26d058d4e263a78794a70b10240ee5383881207929c0c5a900c509e60fe8278a6ff055c982537b8d224cfa320c239058910a632085070af6127c21448d385064d62096c4c50259203e40788d2a6f317f421f84dca3db055c8f6536d899a4bfa2d9c5b30a9e15c29aac8950c5d4d3e2628800a66315f4213532f8c5e4ca644a8834a62b011c0305305818a04e27f7c3f31fdd4bb60198092a5c3047498a52d7850e4922967c03b08394afe8f882c4a54f129446b52a5808e02b294dc253262149a608b811f061947e61439352a3df011c05751ed818a039210ac58d0429467e38083cf26b13b0e139920a914b05e44528e13801202b2705c5d504e618c2583c22f046a0c3246bc04b0849232624f8424863b00cc18e48bf81f249a245ec6871c2522e6290936c916f03f476148b188c211ea454c251233d229e04292ce80fb010403e48a581124b82451c6c7257d227625a8b0691271b1c8f645878d8e161a2c2c6c70b090cfe166833e8db31b0c36c47358d8a1cd2398c6c50e611cce3628732825f0224097412d811204b2440c59d23f104ae044812a8163021c05842dd85960b7216fc2cb05bd0b8e16582e28157021c05540b3810e02ca056c087015920fe1d891ee812702140494097810a025a04cc0850131207e16a8e0a83030604230932e901f207c40747e9903e1fa240ac8b1107d003e40a800e8f9320543e4448f9172123a402c8b9100921de44e887690eb22fc45e486f917e21d2405c8bf10151fae46487ea90cf21bc46b481390de204a42cc89310b11e7e454879e90af22a444048519152215a418c8a9106120ee45b883a900322dc400479d916e1e72427c8b710cd19ee453867a907f228c33d483d914a19ea247c851091d20ee427848e888720fc2214839907a110a402c83b0885200641c844285df201417747a590020bba007c7a5001d1e7e3cf800e8f3b1e74007529582b2027c2238138a41711b4043920a83671b240d95291877e4a52939c6cd254949be24b92a685271b2c14952618d9a4a42929c6cb24dd4936364924ca48b1b24922524f8d924982923c6c9249d48de3669246848b1b34122413b811e04ea09bc08f026d04f6047813c827f023c09f40bf811a02fa3a3c6cb0e8d0d3616a834c86970b541a5474f8d961d3a3a4c6cb0e9104e604781388937105c24d40a38116028a052c08b01490276045809c8dcf1b2437346e38d921b8a370c6c90dc11d36365874c8b271b342c94bd18d9a2f422cbc6cd0b2d163e366858ea3ef1b348fb45918d9a16422cac6cd0b2907ae16b81ea8173023405c40a18116028204fc08b013d47ce36791f2894f1b3c25344a98d9e12a2256c6cf09591a363469304a3b71704939486d912621b28d9c8230f5932ae3978caa816f047499b8235045e4b0c05b81dca35b12942218425107622e441751a584fe0c3244ac86f1129431e3978630a17f0a1c31d40b7a58602341f982b9061a015c05b501b828204740f3499f823a)))) (q (q (ReplayFast.packedGroup 6 0x229645287b2ab83066c09f55bf8cc61202adec5310a2e4352addc3c92b6956e611294f505c556de0f7908eab6b0cb420740fd81fa4cfaad9c30305e60492ad8c04708ce537ea6f8060ab5f1194ad6c65508f53f5e02380331fad56ae0b680beab531184a6155a78a3a11e2ad2c35314e9568e23688d6a80f1a1433e9406ab43119c23c4067842e019aacfc255013131362528c4ca0171ad43914fbf89f6318e1ea874c97d72fac7df855d1f812fae2b0856520152fa6254889c967b0dac1b8835f18290d6e59e835516760d4459f4355967a0d541ad8bd49763318c5da85a117612f9e02393a500c52f665f48be70b4e2faa5e9c4630a2a11e259ecb3d17a60d9c5ec5517ab3e3166a8b8c58ab3f567493d8f34ab3b3d6c7a8557baaf63d22acdcbdd2b363d0412a90eeab372f7412b825b1e412f76acd8be117ae0d445ee559bab362f641ae8bd4ab370d5c1b48bd2988f094462340f781f603dc0175599806e0182acbc03b0129545e1298f5a914b48049028471114950762ae841e86930d24a8b81e4a44f4b1404c41f9a44e07e28bcc047009638fa7a3c03b283931c66388f469eb73d6c8bc825521f53d6e127824b220931664548f5b18ab09247974c5381fe00ba582cf2d0aca3df2581c04701552c065808c53160612bc5824c53896612c462c4b0198a62c0425a8c54ab2b119c0585593809611b40594c2386ea0d6c61155918a2a11fe231847eab1f119c23d558d928611eaac5c2532591519e3519466ab1322bc44c55878b4a2e22ac2c8091175318e2d685a318c54b2601d92c8ab071144ac0c6cd0d9618e2abfc0352793011c0314c7184ae3c8a636c037279131ae226845305fe016c9734b0988364b64905489d9612227463684b118e1227644e84b318d555f62da9260975f2ebcabe8c5d0b563192abec5a90b5a317a5d7cbb3176a169c5d7557b894a3d32abcc5d508ca2002abbc845298555d60cd932aaae7094c32485fcaae305b4281547ba8f61ee2ab7ce13025555b63da9528aad713042318804aad313140a39374aacf00044c855658096109aab1c3d1051d558622d809eaabf148423c552d8f6a4814a968092aabb116c244555b820603e403c55598282038aaabc03b29cd484e03c807b040a484aaaad23309c1554e01f945caaa31cbc278554f909e2082aa6c33104854b969728098aa970ff41615549899a062428155478e26137aaa2d31d09bd512e23484a52895550e20e9541a63a136aa9fc1832a6237ec9eb553d823a01041f983fd08064ff46fd80c327ad54ee0c280b8aa730614995553788ba49aaa9ac8d908f954ce019804723de02b49818061077a03c414d81fd063954c6090952f85ca038aa96c001015917be2f78800aa57012421249918a422642a94c14b2a4f00ec0495525a6d211f2a2ec45d28b918563a6874705e619fc372460d8c1a112430a5253899a04ea8f9c4f724a61a448f95523805e4b9c105830caa431bdc37c8456aa3f0cd409243bf877e1ccaa8ec28b2a37063c9a951ff8072157c8ff55198de64be2a8bc3c31c6954560ec8393081d544e3768732869304cc1a455118876211c23d550f8cc222c2a86c46708f65324057550b8bb61842a84c6f50e95121622c8484a68f13049a355078072096404a550588ca193423d55038e7a18faa80d3310c9a540241ac5af0f4620d2a80d4bb116153fe0a894b9298553f6293865108ed522e24d948aa9f7174c3848610a9f3126c9ff54f78bb6182aa7ac7e70ff5518ea319304a9e71144307486fa3ea21bc3f154f180ae1012a77c6d925460f9aa76d4c908f153ae266815d260953a601994e782a2024aa72c9310179538e230852f29c302f4a6fd4bd08f14e969d287aaa9bb052c26284daa9b7110c91984d8a9b3055c0c49304a9af1b242e4479f8f3e1edaa6ac1910171534e9cf84c128b553460c881e2a99f4e9442154cd8a5205bca65c467298e11e2a64c7c91099531e4219205254953160b780aca98714a423c54c1a6621754a4054bf908611daa5ec7b11099486690c8426a2eb119c8ba54bb9062211a9f7c5db050e02ec9f7860ea973236404951ff8bf647fc04a54b791b20252a5ac4c5100945d6230846308ca42cc8d391751fca4684a59c19123f148662cf9218a963489c20f54afa40a520aa56c4cd035152ae411841ca953176c31e54a7904251f2a52d2d9083d528e35d927ea943514415a80f9266d527e20f87df905220ac3ef87b103ea002c031547f900251faa4ec4a509dd526e01e9494a933489c0fa5497806e52569ba931d0839524e10b82c0a9231ec4031548fa88652360ce80b8a9174ffc30754898a9e1a6aa43c807116952162629374a907012c23680aca90320c441c547f90b64dd2a3ec037083951ee9199374a8f34dd442d885f240220940958005083951de28c817508e2012c25284ef10e251d63e49428a8e71cf431c5471a6420f448d4546f833e4c82a36c2730161508e09e9423027151aea35841ca43f11cc90f546ba63a4f1aa34c70b0a561382a33c3150db15196183828e8e03213c42d400f801e20ac20f43cf8e020f3c3a45463879a04f2a30c19b2641517e43a8714a8bb0984050545ba466110aa2cc7c910c9515e0b680b0a8ab08342ab81eaa8a30144a218b0728a1514e186945182424cdaa27c105095948462ea921090ab) (q (ReplayFast.packedGroup 6 0x116c0514e01877654626ffc18926d9228e2cf88a29bef0e54b284de38d9e49ba6eccaf5155a1dac57b4dc7999211ea6bcc3fd058d33264a1841e9967515c982479d81f206a2164c5372d450a561e28294825f107c4a1950480fb4b3c4109201025e35246648041259e20ac98b95270282555c410920500fa376423982c904e602c40b68d6b023a580a164c0c519920104967882b262e549c0aa81412aae00ec04382d1059e20843ce804b008a0b246bc8de3196637dc08e83fd2d7a4f5c6ccc18303b9355626084ee96170544a3d95568f3f188c27846298982143c30e86292b222c2c27843798a225542097c14b025d01f66e3808725a2366466496c906f25b2c03e92c52a4d0de62158e0080fb4b4401d96cb0f3e549c02287bb0f72204c9198e011aaa4b04020807d1af24fc46ff8df706f248546f14dff9966057c6ff96cca7e308cc2c693f10b9537fe06281192d9e04240cb8dfead9b057c16496cd061a17842c48998ad9f041498284cd1bff4f1c6ff56cd818a010416482cd059654c41868341027a2d5426884cf05ce1a6ab65c14102aa05441648cb31aaa37dc6bc92c100820314b5e95311bf559ae41092ce9b3336644534379849e0de26ccc03b010e0b4416796c91b320114b3556c98076021c16882cf009659ae3ce8821083936660a8815525a23664664552988b2488a664c03b1992021c16882cf008e1e74a534d99859201046598d551af237dc062811d2d7a01dcb358b071bc648f46cc52d1829654a4968812e9b8f00ecb618dc6a3db010408e91ec825f0b44166812e8f3f0b44167803b0f3e549a4ccc9990c71591621580810472591424656c78a9e16dc8fb56c580765b0e2338990a83b1964a0e4379859a0b2c0a783dd06f156660249598ad831184aec56bf88ca1934b1c93bead7b056c1a08187026d5aee13180a0ad7305a4a0c56b78bb618ea999c519094a11a427752c180824cca059c16d04e202ca910c04b08da4b0491056b58282229aab1d32b2ac646a2921c27324855ace2cb85caad630cd437256af831e42d2b56c57d1105267e020899ead57119caaf56a980762642abbc4672aed5a9eabc94bead4b11c413891eead47116424556a1819e00bab4fd1f1058d4eb69d687b6ab4f118cad3569d808e50a2b4dc045168d5a6626084dc8fdb105c3f6542d808e50b45a35697806e2642b4ac43908f15a4e0ae92f0ad2328042598ad293fb27f42598acead1f1abc370568d88ca191c23d549384e2524ab45c4c108d22002469c4d126a6234cb3656898c7618fc1ea85e32d0f13ec3a554d9899a5362b42c72d0c715a0e02493f2a98f119ca6394c2a933526420f5681818a04fab3fc46729855246a48882aacfb1244253544d89825132b3dc659116159e602892d6acef01449959675ac3e46a2b39c1cf2b6959c61c693dcaca70eec379833b101e1cca0d3d653034e519ab37c45d01494e5e9cb9560acdb031409b566b82ae045c0c19602a7e711a49f956698e9a1ffc1e483aaaccf18d422b56658d4a1bc42f8871485c31aa41705663811e022c8d8cef32361224e1008621112506b622981ad039e1412b30c6a10b56597e18f86d8a90f03c4a43565d88aa02340dd8290acb7202493b54ef862e16b4351877529dd59661e5828cacaf1a7c2d686d8acab1a9c17056538d460b7ab28c3232c9f1adc93f564d8f1a0cbc90b564b8daa3df2b24c6ab0dc1591e9779512ac8b076c163564387a61d3239ac6ed0e6959061d4963f87960d327cec14b1f3958f61e5863cac7706340c993d68f8f11cc3e35639928611f2af4c4c52bd24b4404b49cb8de61cd24e3c9c7139550ee01980472876018ab19c6b12c6558de1e3840eac6b199c23d563386521b9ab18c3290d6249fa9fdc46d27f558a63a58638935758a44d5562f8e3e1842b16d2ef0fc158ae12f8610ac5324dc26b89b2ac4f209441c5625882e03f2484c90b121200bab11c32f0f0e231ab10c185252a007405c561f87a201e403d955b0242081418652c1a5824cc2438c7c910e15876499924d00ed586e1cb8410ac330f7c387877aa93b1304a4e561782a2025aaf8c03f2be1585615783170561584e1278155012d504e01c9412ac23057493541c787ba054c0e3560f8b3a291ab06c1eb005d1f1e3e380aeac17012c99856098a5e11da9b4d36909b9581e227802ea74b4e94030560582da042c0f05603818a4dfc2679601a81e127407247c78f8e22543185421806a5082affc46b2bb14cbe235932f2bb157f608581dcabf7119c023847b297a018aafcc3b324b957de01f91fcabeb05940f355f382ce097404e40c98192060c09c55f182ce0272af7c15326a157b60af92f0abd7030c08c80e8abd3052c09554f3888e53ca171c31505c5579e16683b9100d57961cc8726a43300dc4228843108e208c41689312432107aaf1c4650c8e11f246bc46d11ad5076ac6941ca7f7012c902882d27f602baaf0c45d04c6028aa3ad2a7009651d441b55df809212949d98424abbb13140a3812a9143054c28984c11141235e41692050096235c0569571893e55c2aedc04727c957660248426abaf087403155d584a60252a1fc03302a250faae9c41d2ba34c7426c55cf8172079402b805907ed57360a893c589ba4f1443255cb8296229aae4c85f2b8f209420d55c58e3e1832ae1c45b2831) (ReplayFast.packedGroup 6 0x2ec3f79758ad23484c32388b9055e00fc028808d28de52348d481211b2a0c3414491389b2b1a64342869725ce365424e85770aca26b2568c42d15a1484e45c921328e200fc028808d23524c8407c81a502ba03140909772a72b5bbc81a5213855e22e401f8051011a51bca4691a924260a3cbb4820b272a091c04e80a1088a03329cad0e3007a4e52b0ac5652e8d484e01f80510176048418692e91beb5dac0504ad1807e01444ffd213235122e6157803f00a201dc03c842d0b7a170c2e288b90cba191c6fa9691264204140ca96150aca2b8c56884b313fd5856bb790f921ea409428e96152b4d5a46028803f00f201dc216803f00a251c4bac90b525d25064b9b80a09beb00fc028808d188e4b9c6fa8df3089e51ca45cc051007e01e403b85c50b86023445c9471216a4c840828d96ac2b1294421884f2e65365eb488aec988f51bca4690b491734b9c6ca856513b10abe15786612e850abe330975f28c20abc21d84610fc640a40a388b88fc700f42b2824d19b10abe0468051007e1984a37948d2ee246a4138805d08f62114425882325b648c492d96b92eea0aba16ec03f1b2d0abe138828f03f60abc123975d188d0abe2cc82af2c2a08a43f187f705ba2a02b5cc66108f621144119231007e014405d8121061a365e97496b91b2d5dd6090803f01ae033cbb9d419088a548abb8c077216a245c973576f88c2118c8be576da3525d6410282f7047d5da62ea9138aecf0b6416980e8aeb70014aee5759a8e2069499049fda14227f4b68d18108c25d9487d49fdaea65d9cbad823304765da401f8051011a4c84a38975900ea1714290853f15b2242c97396d113f95d9eba9976700a200fc03b810b2ed25db432a91e3238e1474ad384a5108e214425c576daea65da4ba1576bad72099aba1c53f2e855d9ea38932100a200fc03b80f901765d9abb4d75b2ed25dac8e3910f08ca5d92bb5c4612eca43babb4d48d28de00fc028808d2ed25d8c85a576981765234a37803f00a201dcbb3d76708c2381c9a2576782420c346d69765807a2642bb1c6990d0a4b9cbb0c49d12055d7e2168ab6aebb05a404e575b885a5d6601f8051011a59d447f92e6aeaf010408c80c301c9250e4a1947aaeab050426d57539e823cd479c84610cc211ec422882324623c82ba8c15f02795d3e2529732aacf559c9f9574d81f20c3292dc25124b54cc6000882d26615d2e08c80c302115d264a19230aa2348c401e8565049a2094a888cd8ae8f175466c5479898a051ca3c57458caa199c8f257438a422b5aba0c3cb051d4d460a293509c33094470c573d898a5cf2b9fc565121d5cf60a384daae770a2c0cf80beae7308cc2c685ceae6f05841335735a56a17fab99c171098e13ba3d2c80b0f495cc6062815d01c95bbe04496eead031334b40572f878e102ab3ac051007e59d4990572d82ba59b2b95c1530a26228442e9350ae5314ac1f081c2ae4f0144219501785064d4c1e382c29de7024477990169a8305040a5815125e23502b92c25521d15c8eb40816aae4300ec0a5971d2e3f48d404c548d80ae5232b8ec4c502961372b8dc6cb0d9e06442845719886223fab8bc3fd07595c5622384510c215c4e02c9442ae230a0c9a9449189221272963d2c701315c1eb8390f0ae1f0a0c0c780beae1b13142608e6eae1711942308ec480cf0b1c03381e6ae130ff42049148ae0f09548a35705880608dc1635703823a4cdab6bc2872db654742ed863d2dae0b0c34984090e955c0601d94b7a96e11eab7fc5271d0d3a1674286511d0d4316232846121894366287852721b15bf602880412df710b403d53c782a24f1ab7cc4650c9a11dab7bc4612deb012490c56f38bb64c7ab78ccc92b4d5bbe263880080cf042c03356ed80924cc2b75c4c5098241aaa47c051291d4856028804124295a56b4a84dcadd30b6416a813ca7c7052c8094d6ba36651f26a4c0b9032a510a694c55b0c150b4600782cf848e4b2203ec19b0171003e03e8d291a924f8c2ad8d6b05a20b3c01d8085030a003a9f1cd491ad60614a79937e9ad700ec9638d6aa5a313449f14d49a5a235226b5d5571ad511fe28e847eadcf1074b72c94309015b8e2318990adc3116490485c324455b7ea9a8092adbb025423287bcadb706449a9532f8afa4cbab6cc67f0d1e15d29e5d2c327955b5e14385db217e4b5c31e82c105864d4c08183d5065647ea007c0b9008a003ab6ac43324115b4e4238bd2ada31b3c082830cad9f1c7ca8454d78d9a535aa58c3232c6d0b2e16082c30656090a0fbc2cf059607daa15d42b272507dea5881f6a18f11bc86356cd8d6615d2b65c3f9058d5b262159208ad77046499b56738e5e2bc2b34c1511e8d595e20f965192862f4ab01c7090c1918a621d8628a93300f4a4c55eb82ae580a9a7c089269d57a69589668a9df0aaca7755df829657a2a3ac4692bbd2cf6236947486ab2cf41aa51ff84b247faa7ec46529f94ee601e93b8aacb00dc5a34e0b8c92382a45bc6cf116d4bd604292f4aaa310ac90a41a7862a069aa98c45b264d26ae0a089aaaa331d9cb2b52a788da4a9a93dc25324f55456020953097bf096c5ef4c6b85fa31aaa82c3232a2951ee01e93bea8af00d49df53f188ba5aea9ebc3c72ce5224e2cd8892a6db0104af552c588da55924e5c3bb13950b8e35182e2a4df))) (q (ReplayFast.packedGroup 6 0x5df69288578addf01a48ad5615a8fa52fe98e939ea72b11bcb774df3a8fa13146f95357818e12728cec0691e75461687b918d22f648c46f9d76b10411f8e8c390f7231a11bc6f9472b82c6038a034c00d00d21f8c021872aa2ef191cb0a4df38112131c6f4c5d52ef91caea5f978b1bd25884bc394bf2f1637a40c894d5291a0164a3e8521104a211c9368163088e5c6c6f9872b08ed37ce32e8647233a37cc29c83f703c537a60219621230a37a4231851509825ddca3e8821104e48cc26c85eb272937a6b108deb1bd24134a3e8521098a209c91984d909b61c2438981412e9245da8c2d47d0a42209c4129233108e49b42239357230a11dc32e913aa30b10e423084d90e164612bc5d4bf0cc201742178ab6a97f52fc89b5749aa3a02ec9e5926905ca0fec07383a924a20d32a5fd4bf2e17118cb4b567588ca2642a5fc037297e264423091bca97f00dc02e842f2d2e1184290950f156219a429c91c89d6b0044a9d4dbd81720074071832303b91f8e00680690fc636f4a5f970b2f163ad432396750022535474597491d6159d632396212cea399abc5c0431b7a1f8ca5f96212e165e2abc7c691267e1422a5fd40d007e5884a5f9787af0e5ddc3239138af0f41348c991358a42311c3239134a97f00fcb108661281a5ddc290903d22ca311c89ac465297d36f63f18ea71b7a44da704c521007a253c23b4dbda81a458c8b786552b222114411841d007a43ba3f1c7e3226e3a6c05d951d00a200fc990818b1c125ddc32c8dbd1b765e0489a4e09a81a44ca3f1ce090cc25e1c3f1801129aa5e367518e892e935d24ac847e3af0e1f8cb10978b8cc239942908089098a11dc4229511aa2220129b3d36708ed1f8e330843b08c21f8c74757878cc25ddca8e80bb00a2503401f932103165e246e78dcd2f03480c85a80769c133a9c05d951d00a200fc990816d03165e0470486690cce5e1cbc580771bae42d2bc5d20303a2073c36486cb0f3238b2bc3c051007e5e0405d951d1c4a480c21680789c135e1c28784632a3a11dc421884f1aaa1294bc48e09216a5c0abc4c051085a4b02bc3d40d22c5141e36786cb0a0d5e1605d951d05a60c8c9e55783908a2f4abc0d2e924d95dfe85a920300fd22462638805112101a60348f34aefb589c918406980d200dcbbe84611eca1984a87577d80d23d04330977bad7211eabbcc713029a1372034c0691c715dde2909591108a208ca88841d000655aa034c00d281a01a43308f3d1e42564428a87e32a2221124d4c4a513515dc61e2840c80d30034a068f7708c65d94797400d801a01a4bb89130aeeb107c932d2650bfd5dce4169682aee33a848ad87df21d150de3e69436aedf19248ae576b8baa11ac40047df806e48c42b2824d043a1f7ab73c147268b1314a4b49a1894a129c4d048a387921d32034c00d00d24d12395c4652271044645181ff02221caa034d6e700d25dac84a576d88c244babb5d4e1225d5da69ba843913215b9e0348e9a96df054c5b75555aaaa209ab06c70306955386297803708c25382a87c5212dcd4de6b5c950e80d301a49bc86612d725832bacc0c503495d4e01b973788c22642034c069214154aeacc84b12a554af601b80bc80d301a433093792d724af2034d3792d72569ca61843908c246f4034949702d2051c9789064ad732114b53c82328f956ae02295aaa6f34de473c4c478112311ab06c521090151862ea85fca6f33a9c33092bd1d4e4de42308e9ea6f321140dc88030cc22644001852928c23a74128871302a64de2a30c52902d25184a88c43f1046200ca72c41b0bda1362a30c8052ad6131475192f11cc91b7636e85c8a8830574a205345a68a3cd29aac6612a214d16786800d1e8238e43308f39006e22c4a728846801b00346e5800d1b7a375c3309345087611843f18d9ca68b198423d8845104648c46c942af8e521e52006c2af22620abc9a296a7001a37d68ae90e91023175432487e2833b11ac9aa400d801a0674a3880bb264200fc028808d1bea111497494612d7242d44085461807e0bdc07f97372c1937d601f8df4a6bf1304999419d9b92003405d9321007e06740ae80c50fde0274a8a8266833b5d64bb696ba801b426ca30947101764c8401f819d02da01446e4830d024201dc10b90e920760934a4c84c5028e0034095935f24615a9e1578f3aa6ab15f42ae86490baa107c66c888310520a6c9aa5579800a4804aee5345855e456a4fec4c5136f051ca4a42afaea627f415789b72129311e2629578936f0abc3308c47218a4d14b539769210e422c84884a50a2a56442ea8119108a14fc25689b72ad55da633092310fc620942ea88472b22435ab53c66128c25a9c3f185d521455a9e84890132ceb022429084c52d4d4d16028803f00ee01e42168233188e46a4a38828e988f0abc99080bb28e2311c07c8d6d2689311e99094712cea02ec01f8051011a01dc11d8c472d7203fcb9b81eb005e11146fa57378d2a1a0424e936d2eae05a493f56b9807e0694186815d25d25062623c051007e01dc62382d905a61a64342849d01d151961819464ad2320a495a8600aceb10b46b69674a9331594a4c5213878e0e5c2054d958aca157484648b9ac7248c2157c03f00a2023415788b90216484c3239691024204642908d952d7243f48c99183007a129442a56b9a642) (q (ReplayFast.packedGroup 6 0x1c8a9d5d691083d01860308092a74b489c9d58888a607175432285f8994b175432185f89887195c3008c430e121dc43b58759191a4954652853725261ffc1d4510387fa2f7a18ec047262a4c0c0858217063a0772880c0472749019e0339101220554fe365863ea207440c06595338aca54ca881c5e7082a096412d953f220645242ae865715c154fea9f83fd04b2091c2f3841515662a8cbdd82c712662b8c3ba90f2af77179c20a8ae0aa7f0964a99c55d21d917ee2fd843b08ed46de3d687c12a654406033953f2592091c12c91b72c8a44041fe82c7042e3a24bdcc0471ad64c0a880c25b04b2179c8a48e8d0e4e1c2ca3e852310422b6c416853721fe4a9c88051b7a5920964a9f91b704b6091c11c8d7900765edeb61913eaf4f0b4c16a83a4af4b111c244553faf4a54faba3c537091954fea9f803b0e165d1cbc9c56524625dd44139781887e48cc3fc57478e1600ec20e8523104e5c849198f8b09b253642608fbcaa7f019c7ea54618856047404053838aca5a4491852278c8a51827f3cfe52d063f9a906d4d91fcd46de87482591d12096c01d91b7042e57ec32e97092f2546de123920d2f0144363229746a0370b1416083fd04d934d632e8ab6815314b405443bd904a211ca7e406780ce46dc204803b077a14ecbd5901b1a6a091c12c82c7058601d413881e7270605040b6910d0aba107c41092052b26439a886c03b221a024a69ac4090a7600ec69a97ab0a76102401d922700ea0b141388095221b1ecc3db9205104a48c4905910ca70b1b243658798a44f102401d81e7270605040b680990f661edc90288252462520c8864d358aba34d280dd7a5077a019c29d91b70812179c01d8beb1a6b107c4159317203602623f1d20303cd0ef68db83bd2592096487482590076119ca0e90ec877b5e9401d85e7236e2fac20f882b262e019c04c8141077a34cc69a8155029644fc7ca811d00820314b5e953f27090ef601d85e7236e2fac20f882b262e0264412884710524ad47e786590fc6180421d84d708ed09d6913841e81570ef412382c70586085c13880aa80c311cc02387b30f6e481449880ad015e09d4030431d863a0afa055c04728764c0c0a087ab03c6481405557a38da21e6a8dbc0672f465edcbdc97a70aca48c401d840904720b1c123882b262e02640a08821240a5ed43208271236e564c0b6811d270946de8db85d508e617fabdcd7a72f6a102411c82c7048e1904138803b1d7a0a0491888211056481498b80992296372c6e481412b26480c0b69384af4f5ed420482390c82179cbd3911b08e6175401d8085083a2084400944d098a4454a6c902aaf4f367c6d0840904e202449c58ebd0502442490192cf1042059490297a727095ede03397b52f463f2abdac42b2f555e8e204806704720b1c123864104e200ecbd180950f6648149058faf21cd5e8ebda8fb30aca10240338239058e091c01d97a31fa55ed67d9840900ce08e416382470c8200ec75e828124622084415884f262e02646968d2b1f9205049018461270a079c0b6850b0a7252747e657b388c258e62909639259d17fe0428829104220ac95a8801262e17fc26a8098af63175432385fcaf5f175432385fa80cf019cbd6cfaf1d115eae29d848c929f253c23d57a98f8620c495357a782da564abd0c16d03c55e5601d9794a44f0554913579582aa4b1a033c06708125e847d7979525915e86bd097a584b23ecabd0c03b275a0252a55d4ab0f815e568749793808e091c01d978104e20afc10b95fb00c617cc9ce5781808e00ec233950d23de17cca5257738ba2173c2a78576877b00ec04a87b3240a1edc498804700c2042c031821703ca0b1418ec16d04e22c0a13ac0f1077a09d418e576daee62082033c53b081200ec7d793ad012a024c123814100ce078c3d5816d21ce52bc7d940ab82da02aaa95c20f2a454df6222848aa64700ec41593170132208404285d52ed61354bba523b8e164df2316c6c50d8e18b2006d23b001a44da871c65d26450036bd0800d21c648ecbca803b2eda5ae423c847b0be6107c410882b105a1ec4a95912ea1c748ec00690e3001a48ecbd097811f5e5e4c745940d21f15e068719780af47191cba357819f5e420cbc090f4ab1b191c232958cadbb191cb6e57a1a47644c29cad3950f6548ee91d958b00195e7e224863cad33144cb4c523b801a48ecbcec7b7104a4b3abcdc03b2a1d5e6612592c8af2f208c9675795a5920032bc9c4630a2a2482bc0c52f08c22482bacc55d00765d2632196acae03030cbac56ef8196445e2b2855d222d58866cf8da1216957f61088594aa8f1194b8053f98496443a91dd41321dd4676191830ca1c709648715185904a51ea75ac26914a51f8e32c923a80d3092c877400d8fc601a4006919d207637d675a96208fc74674021800d233a022403496ef0fc64fe42628df523094fe689884c526425e4c413882b1d4248cc3d8803727f244fc0a69546a7f302e402280bb2a3a059c6e58dc921d24f2c10e83fb2bfa01923f1d6ef001a01a40c893f91bea1f8a9fcc00d00d24674b778191098a049cbc08163013a099cbc988272466372c6e491572e9214349fc5793a46251f4748578180d200348ce818f03165e04bc8c26727215e0602880bb02ce027c97492c11b965e04216578b829a1c4cbc3d54528f9) (ReplayFast.packedGroup 6 0x2f9c0b694f3260903263b29168815702ac06482bd07d600ec20f8825108e20ac3d88821240a091c84d803b08ce568428585672dfe0ffc38f879b058e17043064567a792524c8f743eb848e0ff416182710076059420f882b0f622084902831d104a211c75084672b4202c428597a0857b00ec20f882b0f62208490282470eca0af474190cd0713011c9e48467292602ba15ec03b083e20ac3d88821240a091c3b2816507fa0c7415e8ecc819300ec20f8825108e3d1c7d080c91f950e16345849c857b0ff40b28825108e20ac3d88821240a1d9401d95a10a163a9c98a9605057903260a58bd31f1a53647e640ab848e156c06480ab070a1834384871f071207bc2b3943b0076024c3da884507d63a1cbd98e7c87d70a640b283fd1426286c5048a110b8a287418d87750db24a8c1f543898076024c3da884507124224bd99092871305941fe9796870b1d9401d97bb08ce024c3da97931b5502ae064855b048e0504696860d29e61c7c05581f303de2c0cb7480c5260a04f41a0838507120b1c1618a77046208dc14b85bd0bb656048928639032e5b3a055c1410156422484993e31cee119c2939305008e56840b694ce815705041fe82c70586085c13880ab1d323a4429384672b42052c4218e63240a32ca055c2710076011c05580630a161eac4989205108e482cad091089a5b1d94850876500765b4a064c7651faa156cbdc8fa1048e53cc0a083fd2f4e0b1c696814b1f1a031406496bd23e136ae6d78dab236e3a52bddd1191d9a07bca1d57b98eca3f42bcbc03b01261ed442297971d323a44bd9c5272b415e5e01d80930f7248cc3db89310f664814a1d9315057a085c085816d057e0784138850b23de10e426e4fd58076024c3da88450f7248cc2ad82471fa21834384871f1f963f542939694af2707bcbb6d43b1d4d2c0ebdc975e857b011c581806304e20af2b69d0ef03de456c753814b008e410403194d912625b4c8b1575f82963992a17c04100f650bc03f5759829e4b1ab87d7951ae95c261869125058a5bde1e4863caddf5e5c41756dd84da0b02892c281224957460b68136aaef1ed4abb554782be4c1292ac6d524a94cbe29a848ca5cb1b3436485cea33b0ffc163517382da520a892c2850619447eb3f88d991b2555a88dd1f10581440e1fc82c49b4310141624d9382824bc2448c2d323391d96a2387648fc74a7404947659f5e019c8404601865e103a297c52f124117ee3968b690ebe1d9456c406780ce22448d4806704fe446c44880512e1e59e46d087e31b2618046ee85fa8fc7447c99746019b42446c03388912cf2364c8ae45fb80ce368430088912cf2446c8b9840904fe0144b87803b08ea364c892841f105220ac41292b5262e211c8b580990cb205042fd8ddb0a161f8a6d0d11b00ce2244b3c82592206368410b92e4a2e700ec8b9954721c645b2aa3c25921e5446e033911b1121529e2048640855f19f434386cb055d4e560ad81dc9123019c44897bd25914cbe03386010076449420f882b262e02640a09173081214ec9c281e303ce06449e783350ae61a149e5489191224b22991c67d0d121b242bb85c6a23f00ec87190ed2a6648c4991914ea1c717542ae864319b140be26984569b27032c01d96dd222d34d62689359026d310ea2694a6912336844488601048e096cb8482c29123096413888910baa43b474490e70c864cba448c067050609fc12c82472e0a36446c993ca8c03438c033911f235209c4a9c9679281a34d42f3803b082a22448179125083e20a441592b5262e02640a0916b0cae310c3004891810a09646d090eb204617543228890a23f019c8718d350ea2447c14380bb2a3a5b6c86384490c7618f42c9868f0e95431e2198488912311bc44890c6a23f34d488f86450cae45aa88fd5471a6a179c20a90e30076447c892841f105220ac95a93170c0202640a08c438e1a45ac3a8914707fa310a88fc03b2a664432817c03b0baa44342b2855d223e40bc9ca8094aa8f096401d95470aba107c4108da1105a3a24b7690e6aa8f096469a90eca3af1d44bdd865723ad438eaa390e31a6a5bbaaa3d0e304b243a2972d0e72eb243b215ec217057922c6b7b88b0a44f1c3491350e39a6a1974baf4da590965a326d0c25921e134d603387511a6a5f0cbe08da51b421c2c3a8806721c64b9428884c12a8e574491855479d2e44449d2d76d28f94b96385803b2f26448a871c1910a6e5b6ca46848b0506111c282850326f61d226d2c751048e0964bde90172e0a438c3a691030462368c6d28db51b664f2a6d2c6452ce5368e6d18da52795440e1239103058d438ea6a81910a6e01642838d91279534d6033911b1a693686385803b274934d6385875100ce00ec21797b325ca438c6d08d350ba653f62b29774a1c71c2c01d979321c54b96385803b010a17548868645244e15949728885256a05040a5944d1096551ca7e92f120555ece03382592f7a438c32290e72f6643a233ac57b0ce95f0e14391f91b421124244848b03a65a242de82c49b430a1cb6d951d1b415f06215932b010207442464da1ab0218f49f086930e9534d669a8da11b3e4f82aa3d54722295efe28d8476af7b091c14391030585446e11c9702a1c7446c74b96b921c544962b2855d22495eee321864523b117362bb85cc88871f4c22156918d22))))) (q (q (q (ReplayFast.packedGroup 6 0x455a485d2c917fa50ec028808d211a0104216823900ee5aec090853f2cd214842ad890b29ae4b9ca214bfda87657745fe905b048e0b1c1fc91a9050609fcb5d8d6d1add2ff6a1d95dd17f9350e06193fc9a83528cb27860c97fb46a45fe919d2dfa097c02880b903365234141803b058e0fe470d855b083e20ac98b80991a82052c6a19450a33b2ff4a4691a905065c3cb02945097fb2ff4b7e4bff84be46725fed1a9050609fca1d803b00a259e4046818100825aec99b812125121d3c6a4825f058e0ffc2a28e1b0ab616d420f88252136211cadb90d912e22ffc5fe92e70c3e363c1864d4985060144b01970f1a925816bca8d76ac07069405c4d6f9ade0c3246cc8d92b51577611c842cab6f436423b54bf81f20692a15d08f0ac250aaa52c64d110550ae86f942b2185524e09f813902b64d62a1dd21500a259e404691a9050650ec1229493156a2adc2cd85a11566476c55c5493808223fc03c92e70232374c583548b856a294aa1dd2152df950ae32696aca68f04fc09c838307160b1a2e6c6c90d9a19f434485cca62b454412c90e6a5131a1c94453058d021792968c3691695359ea9a809498c314d4b514bb382a2359a5d8cbb118ca31842d28bb2a5471ae424e86950ae948362cd92c4857b0af496451efa75a02628dbd4ad0279468602593b89c2705bc70995dc857b1d9400782bd234251ec41593172aae42828d0c8a70eca0af40a8908ea20b4484a5f92ce857b1d9415e91a10eca44148d5c155114d468612a9144857b5ee48d0803b0eca0ff40b2811d03ba05b420e8821240a0af28d0d7b9001e1d9475387652bb643ba848c25522854236b92913ea0b7425c12a90809fd7118423c4fe780124fca7ead523041e0c327c4ce9d04aa3a221dec3bd083d3ae615f829785ea0a5a740c0eb1cef4e6c072429785e60a5a72bc0c502ae04f270dc04129ae18343908df72c9a0e6c2e482111c36127434c942a9c370104bab80eb05b20c326d7c23904be35e26d5c43309190ce619c96809b3300ec0aa971f17cd35d60b283fd03cd35a61cd82c69913149c387969497cf1c3c9a34a77894a145c3978c88926b0ad42e4488d84be57122b6c55b1c350e261e182c4815711847fb400fa592003c45340618e1e1382007c155288e02ac123800f00c20e2485b8d771aea08e421582c1058e0f14a174389848e59148a1431d818a03260ab80e280c3003c84b80ab048e00ec18e82c900c203241c48e9c80c34f0c030431d8eca00ec7f58eb928fa229c0a5831d20b611c4a6c91aa819311b423891a080c33f9c72b400f8156003c030888d045e15b40b28247023a0ff40ee81e70192116416183d1052e176c911950b24c2035431c48fd893a039a446c2471af215b684f80618082091c11c96450856554416392e507da0fe46b68dfa801f02ac0078061028205947408fad28763d1c0f7908c80c302ac030800f048e15b484f83fd0586081422c8ca904860cc417280e72e2e1ad424e8695052e15d4911456d848e35e484f406181560324007c88d14ee1164030814102ca003a030ca7708b22234123856d00c2003c11884591269018622c82471af2003e7a38247001e0a642ad922300c207bca1d8e7880c300ec73b8d6900c242422b6ca7708b22234123803b0ada085c47e8b03210239e45f393c90ab64e7247ec23108b20ff4b7082c32f4e0a5c181830507a20f2c02d81dd03c60eac1d280db0a6e1c6439080cf01ba12b43f68dab0ad6170c0f588fd005d15b653b8459111a091c01d8d791606420473c8d6f1ada2f9c2ad856b0ada107c410920525a24c140b6948321312f9e0238247244653cc851930508e605b45f380ad03de5292581c14b202929de4468765160605040b28a76960722343b28b031b5e085cbb64b03848e1d945818f89018a42841fe96bd2f4e375c11891f124d236627c4c76502964102726c14b203d36be12387651af229de741943b2b6e3d1a446c88d02ca3e82446ca77111a1d947e88459048e08c47d0893587fa5b84bd382c3052e0c0c18283d10796016c0ee81e307560e9406d85370e321c8406e80cf095a1fb46d5856b0b8607ac49a802e9b5753cca45488d8eca3f44123888d018a29dc1188fa107fa5af4b708297058529de1238a76911b091c0a58f891c9a0ff41638f9328fa085c8d9888c8157511c0554d2d903e183215ed48322a102ae15e80ab1a5a450c8ac909f02ca04741fe81dd03ce05b428595a110864814a41914e9a5b091c11c8d2d227e119c84b804100760474160807704e20114a5580ae9a5b08e412396c51af2426a581c765048e35e485042bd96060af47e34b0381562c0c7e74cb3adca107a581c041048e08e45818fa51a6234bc08e80771fde0b1a581c247047229de6bc8fa08acf580cb4a40aba88e02aa1f5c82b0f622d1a15ec76502a23f547a340ab815644fc123803b057a3e9473d846707130c7420e42bda27e00ecbdb82bc863b208441592050f62159a15ec03b083a229c412814b108e3e445e9920c8157091c01d80ab1f9e0af420f8f47104220ac90287b1063a432c1c48e80863b20ac3d88821240a0504123803b07fa5b1418e8eca857b427c8ac80c90ab60ff40b2824700760af404987b5108a568430687090e3e5e5c0f7943b0a4e3b5215ec16501923a94233855b048e00ec87681ef1606) (ReplayFast.packedGroup 6 0x1041de80512cf202342b28d8b1bba2b7a16ec0412e06058c8d482b501390b6e05b8041077a0144b3c808d05b60b7420a8dd10d1a27543668da91a823672346c68d1b4e366c973855d211927564ea80b705b60b741de84151ba2386c87449d5816e0b6c16e83bd082a3744028967908ea119432396fd046a09144ea948d00fa502c00080031b22510c6a38da91b3a1314a6049d58c8e1754876908121d6439c2ae847f0afa21144ea956a9ba3010401e91771ba2375c6e595f7048e438c6e94dd1807a014497480a1048e438c6e84dd79bae386e8d4932b2bee0a0ca504dd7a46220842b285d52cf25bf411a8245291e455ca269159229615f44ea42dd85b602dc1de8051011a08e46eb8e1b00821a64342869305ba4b9c24e834f0e261ca44da4dd7a42a10ac16d8dd715be45dc6e54dd785b6159402083bd00a202346c5c6990d0a1a5c973849d0aee26b216dc0b700820ef402882db23524cacaa895f704fe0a0c20a82b51b1636c46d687e29b1759e413f8595050601041de8051011a436c6eb94a085b70ef487783bd22b6023402883bd00823dbc20a96792dfa091486d803d042e3f9c16d8d8b1c49436e7118e0725ce1584846c57d13ad0b6e11a83bd291e0b6a7f3d42b21b53dbe11c83bd1baa386e56f8da38d9a19f434486c90aee172256fc23910af4cdc09096bb00a2510a2d7c4c12a8502deb3c80b71e86215cb3c8051008216bcaa891a904fe16541de841504e202dc56f8f271e5a35062be855d0c86326256fc5d5246220a479c8f3f112a11ac2be86430c5d215eb3c8051008216bcaa891a904fe16541de8415016e3cbc7b28adf1ef916be70d83bd016e4e24b7e82170b5e3ca47b78f6d222e3d7c01e97488b5f4e24b7e8235042e02dc6a086471b4633d46798f271e163cb4a47857d0aba3cac2d7847f10ae211a6d1c0b71fce52346d14fe7816e42326a0d3892dfa08d41de80b71e5e344468a948f1a8104ae25281712e66131c0a2886910d61f344188fe70255502e8d4803f00a2085c11a82b5014243b497495332886220c2be8d9ca2d7428c8b591650cb211faa03d5f7056a46a29f1d09702c2311c80a4adf8afa158456f42db807a42848b482db22c546762be8561294945deac692309a833c6c7bb8d411ef9424601e9176a11b191c9188825108e3c3423f8f3c877b0ef4aa980b72656062c6d14dc18d1215d2674cce919ce0c32645ccf919ee0c32639c72f19150ef61de9553016e3c821dec04123520a0c13f8051017246741239553016e59e404683bd2d925a8c2ca93c721224b9c84694510cfa1a243458d0d1a0215d424e85610afa31ca1ded553077a08e42168dc0a78f1064222844f0c225b343074dc18082014405c80b72ab6368a1ded553007a46a413f919d016e5bf4b5d8dc1211a4f1c9f194d71a3a156c1de53e3848e0b1cb5d908d008246a4141827f00a20234a2888911a364b9c328896303da260a9e3c247058e33e467b8404a72b1584b56519daaa602dc9ca91a926565b24b5182831b46424602095532cf252340ca909123394e568d493952dfa10b4a455395aaa64e2605b82392d76368a846d1a9050659e468c8d1728a137068d482831a0a340ca284da3a3520a0c67c8cf728a1363634481ea9b1714a4b5f4d498e5e3cca6a0d47b0c9a2094423847e97fb11942318f7885b71474b5f41bd9eb2051478c40b78eca46a4995828317fa062c05b97031baa375c58340b7837a4cac5fe818b2a7250348d4828304fe00ecb51850b03a602dc12382c7046a0b6c6d1938911fb13040a5954285b706f45fe97c1016e46a499596a300a2074c12382c7046a062c0e6853b04fe501c141928908b207e439297a72886374ca9c850b28f635340a58dc083f3184430685dd0ae902de0de932b17fa5a8c0e881cd03a6142c0c597c12a7246a4141827f00760104b818217046a0ad49449407069a23f4bd383a5075602dc16d87091b1607e4b90938883f351ec2b081f891fb4ff46a080c711f92ff65fe91a905061d946a4948d1baa375ca284d498eca46a45fe90a105064cac6a493151baa375ca2881952082458c28c944a9a9306f43b2908d17fa428401d8151013236348824bfd9a922ff29c4d1a90506351c6a294509a9306f4aba96a30a1600ec5818d4920b710746e0c4c52a813526a46957523520a0c6a58d4d28a12ff66a481bd2d46010484691a905064cac04896792122416c5fe9707233a06540a88dc121ce502c8754dc184aa36fc6e094509de705449f14d49837a59e48d48283211a5a8c6a490912aea00ec9638b0382a22c0a6a4c03b1de600ec6a48151258d3bceaba8ef3258d3526995809123520a0c020919d032a3524b8782f928a14676b8081a502d60bdc8c2c0f927f942462a083ff17fe223438f91db2db24e22846c42b242906f60de8e1bae065774a1d4d8d8f6e46148b44d8bae42357a6b7c6632f7d2ff684890ec93db06149ca490b8d0627b20dec1bd23520a0c13f943b0eca10b46eb8dd504721f8eb5d94528383362c6c6830c837b4b241238bfd23520a0ca1d803b00a2242c05c816d033610b411c9337058e042c09083d9037a386c2ad841f104e1f640a881c0837b3bcc3f181bc92174b241238bfd23520a0ca1d803b2cf2242c216818104724cdc16381211c36156c20f8827104a48cc423955f278e)) (q (ReplayFast.packedGroup 6 0x322c67d9215259133ee5d98ce782ca0b5416983fd04be0e9266ac03d2dc5322e67b8bb3176b058ca0a456d99ce15b466a4bad806e59d2395c21d147515b617882fd047a11d434b86850d320bfc217933f0ada15d43738baf1bda369c701821d08c25ae45d68bb5095e11e22b6c2f105fa08f45d98c8b257a33ec6f2856d0e56566295ecc8b05e20bf411e8bb31b8615b490d959919e61cae085872a8adb00dc3d687ab104620b420f856d2d81322e64592c899ab3354230976519851cae16982d900861caa8d2c2232bf542460b395e09bbf0bec1464ce78082339a6edc4a5120d339e5d986850d3232fe08e849d2ecd2a3605b800c94f72a3453d835d15b532ee0ac94189917339c6dd4bb3997e35b45d987b92466054401d9768976732fc6458cbb012e504c5d94cbf85fa0bec65f91a49b9b199c97d4d45826a05aa645ccbf05fa0bec17882ff1a8a322a6dfc4392a85351665d8ce78496364265fccbf007e022c65d829905f60bc46a28d6d1b86339c695805125ce4fc42058ccb1b7d339e230829905fa0bec053804b051a339c3e192051062210c962847b2b4e56bc2bd86691b9a376c31f873d1bbd339e16a82d919cd351665d829908ea00346958d6d1976370c23382d505b2012c6ea866108f6210c9028ce7a85202b46a28ce699970f7447c4cbf997e32ec6658d910fbe3754809c04327e132fe65d829905f60bc42058d6d1b7e0f7465f4d9b85e20bfc16982d9202525be1ee896e9a9729d4544835d1555339e056816f1a9532fe6c8829905fa0bc411e8ccb043a28e265dd0911ada32ec6958467197e339c0b781432cfe2114a96884299cf366c65f957719ce025c0a0934e9b3732fc6ea82591b2135160b692bc99cf358ca838d44997f1a5c34292e919ce022c9c48cbf007e501c022804b25ce381c6cd85772e7d501e2339205015a05b4a148d4b05aa0b6495ec13f099a373265fd2e919ce4af40ae92e9197d4af69a78cbfa57a32fa673d2e919ce119c29494ed08ce02b400096c2a5d3119c9749388a7c71f0490288431006119c0438529028e1314b0488050bd613729ded2052713210cb3f52e9a40a48047094cbb997635b484892e899cf05b416a82d919ca339c0ba813f099a341a9a7c2fb05fe0b5416c8137295a5ba2981d4af0f654ba617e82fb05e20bfc645911f1a5532ee6dd8d6d21220b5416c82612aa632ec69594cd1a96531c0ae95d0a57b347cb5c967e997732ec233967f108a210c02187cd240a59bc709815d197d48ee3da88230f624ef2848cd6d1b764244a708dc2a42b364412a8dbea34b0bc417f8c8aa2d71c4c56d5091816e332a842c2872d6d24061a88901107d2db65b6835d16b927de08989f6a02704940714f2d81ca0c9c0754d8b8dce22726a4cd491e550d0e06283432ea1351e0a98d8a988f1e6c3cb86df0e820c3246cc6bb0d35221628991d28d1b1ee4919852509c101966a3804328ba019485088d91a8e010c3468065110a311c38997b104ae4202623d091210922163238885256a311c42595911e5a5a4c84890129e5b42448454ddd816e39e26e5c96b246a13826a3c0b700ca39e446c80651e1a00cc235899091b3426c032c8d900ca372c021945d016e3a9c235864700861a3405b852908ee21144218803188e3a744508ea32d26399246cc0651bba23646a34dcb9bba0196a708f2d008651746e5806522b519d62ad86749e5b5384796511780861a32848c64708d64244918824704ae2084412884708ee4f8c287809d188e4274008807d20292f8e5f1882aa21b13340cd8502a1b71c24270508d8a6619442404fe788d61294b41872f1edf20cc43684ec9e5b3cec70dd4472135377605b8ea09b6b13340cd81389b3b117413087e9808602822c1c19b2d0101966da90e91bba019422d926b028205748409345204501966ee87651e161d946d48f2d006e01242358299022651f4292885510522084413882b094a4ad4416885924661ec479595d9097a01942bd85830da20c7c10b82250b921fa42ad88b51b3a1b6438884e10282051c9788ef49bbb02dc7444dd7818a5d426dacdb50aca00f42ea8dd72462209c9198ddd08b6010c346926b23fa05040ae82472eea1c4c84b9485206d3776918882b0f6220844168765007a386c12382571e6e01247868cf71bba044ca468065202e085c16382c107f2469270dd231104220b441388590eca159401e85d52eea44343848e1b1e8a3c346ee83ff022614d429297a30979386e3898f369bbb5a0c79e4dd78aca00f42ea80b71bae116c021868d24d647f4918814102ba091c413977524661c4c73484c526ea39ea6ebc7651a8d374e2628147247536d684d8565007a17546da80430d1a44fc12b87132ee9374631095d89b6b02dc918882b0f621d9495e8e409b671304a4096829b5349049e096ec9b3b1c2c98148358afa190c110855f106a57fa6c5c71309c1351e05b8e389a831304a3a4adf80024fca4eac14912d700e4acf461988461864ac84857ab2255ac42243bda69e216a16ec96b03e225ca16dc25f2d9502deb3c80b705ba0b6c1de90f08d1b0974bae43bd816e0b7416d96791bb6377434680b705ba0b6c1de967910ae08d4a47916f24622094423916b280e4572346c0b705ba0b6c028967904724cdcb5d81210d1a36d46d994428d1b3dbc05b82dd05b6) (q (ReplayFast.packedGroup 6 0x4c7426e4f57843a55fa771c2732a19362e96b8057050e405c88d4d59806e24c441293bb2791355e96b80bb29e1347e23094de98eb148c56d4c4f88561222622c999051930de31c899911a130d69c796a70f8130ce92893ae98631754ab9468d82a21a34aab4be588e651b24b6c25327f1005600a93a086970d2c4b68c370ede321a4b6c7550ec630d21a5cc7f18661d64640406984a601a2140c34b0502120c29d8459023a4b04020807f003a014402a8d1f186205040ec81650e4e0af44b692d517c925b615e803b2f3a02644b6914898630074020811d01c603941928c7492db096c127919a86970a04241845908b60d2c08e896d00fe059415a826a97cb312c6228c3086970a04241853b08b2116c08e92c1008201fc00e834b064a31d40728165189e5914a8b8be498eb0b4c08e838501c231d21a5c041023a03a4071925103b205940ab900b0696566c79b4d1fa7d60ccc646d25d01d131d66fd83c507a2077258cc2d3064a4b0a4b6c2810906047496080411b4e25b403f801d01ca0f440718385064a37ea4b6c281090614ec08e92c100820774aba801d12d91bee1558a30874b0e941d686fb06991d1608e816503b913be0aa896a85030a0422c874509de454413892cf104248149058fd091fb093cbca44ef8e8a0a0401d8459281a54e499584ef237a419428688fc89df50340289407016e00ec9678821104e20ac4279233262e13bc8c88c750132092c882474585021d14a9c932b00a2501c58c940d00ce00ec9678821104e20ac4279233262e13bc63a809904a644ca63ad40d028205540a590571ab6357463a4b1980a2501c033803b259e20ac98b8b19028205540a58d5920aa355c63ad52d023a081499b474585021d14033803b259e20ac98b95d5225d2c6604c8b0984a644ba3a2c28100ce0a44246842b05024b3c41593170076112c222844710522c249838271104220b49028c6f1632094c04c814b02824ad43a281891a3e3e5c2ae811d2746079c9bb8f9c8e8b4c1c3a2850303be046c091806d00e2125ca914b1980ce3f12584d2cf10424814138920b00764b3c410884f104e48cc277806716123f72277d39f028213ba584d2cf10564c5c410884f0076094c04c81411f9a13be28684c108d2129442a8ee309dd18be99f86950b250d26b0593290c5d0a06246842b08b2116c13882811e721054582841b1052208496d87a3240a20b408e834916123b849538c6f1e992c2658492a718de2c62584ceeb1dba362c5844c6f888e564cab895a296333ba47958f771eea564c10f824d0cb605b49ea82ac869309c4223845b08b2123421582811e721054582841b10422c6408e9251104e48cca069539266e081411f832b064a079c0a0816506924e7c1378f570af23caca258f4c963331d4637850d163250347a68f770cb63dd258cc82d240a362cac995a302da127c2818b191e9a32347bb4d8b9dc23bac32d8eec991b157432d8c74963320b49028eeb2b264a9c0b6958c96132c64646821f096a16c2140cf39016e0a0476f462f8c8615f42ea846b0c5d0a062238b09098a0a0408e8d8a9fdf131428681792765362e223943b1fde0bfc34c82f10d0a514c99f8d8aa8770c2c34586c9070a4c1c5f44fef84e250ec0f280411fde0ae403b543b82da564c3e088230836157479f428184e234546888f7d2876568cb05849f1f060a0414292032a224a9c7bb55119a22345428193a902da06347c29593061a148c3e0840310065d540f3543b905e208c582841a96132c24782943b29b23ddaa1dc50d09824ecc0b6937e961311b4043943b161214349539511105d56362818f74a8771304584cb091eea53647814b0984e215745844c4f882a2c146274229862608a27add27b1eb532bea03828e995b0f141e881e4988b32b46228cad195d312e6258c45195a50ea625c75b0ec61d546254caf8ede32ba656c7750ebe1dac656557785fe1a64254557580fe077415c832b2ee1512601d9448960b2c14aa7c55d0ac23cba65dc45d1975550602095eaaa5b49a496183fb03cd541e252850d259e553c6aa434389a20d0a999d3f327624ccaa7ac51508f253b6a5d92a6a99b5c8c9294e138f9a481470954c782c24bc2a60c16924d552be03e819b0b060164ba093529c3317543248e18a95b066c28254898992132c228873d2a16183c31c871b29110faea3e8037008e0faa41ec03113211bbe2088aa08bdb1c7ca85454b8a9617b4377883ca94b052c97654a190120ceaa47c051017d155e10685570b25522e0b79482a90302dc00753b388e212949d995a2a8eb16b4a33422985be53d411443858cfa0e12a29c6990d0a12725aec14b1aa50d6e5c88b8d0eba2e021aac35b06aa2d745aa835316ad2d761b2835916b9514612a912ca89709245ee54438a1a341a07dc0f901f602e2a1dc753155550ae2fd8adca45b48b48d9947aa433012423092192c69314e0f58c530619502e32a921f29921202a03d24907a202e2973c6f306754af627984568127052c049525d8d5e1b92914c4332f4947fe5228a39054628ca701c3c907861c1a079c0f324b937b632c803904b247fc21d94b6819301040644de58086058c6d34dd585aa0b640c28157026d032616982d9023a03226d3c6850d320b4c16c8cfb893a03aa65fc6850d32010465f4c8b808248a22b6cdd50ada) (ReplayFast.packedGroup 6 0x4343934103a22e010ca2e845b2c2249d48fe847502061c9c3a882991472291451b8783056e1e345258a33148e0eec379862301e616642d392711481040e88b804328ba1c9c3a8845b2c2249d404f82992676022c0818aa715120b141188aa90b5a0e2445592ef020e16ce3c0930c820f2a9c47c875108ea2ab43cc83bb0de614d4079861f154a51544e58107153e13ac51381a307a202d4b80802e820f378c017810709590e26a3a8a7501c22a72118c72708b604363c5848a8207445c021945d0e4e116c3c7848a81e71ccc338889b119d03be02e812481a3010c22d961123fa445c14c933b0b662bcc57780ef01a21d443ad87750ee62bdc5558adb233e0f2415b82bb152e103c5388a49059a0edc17b81fd0cf103be18d831f15560aec52440d181a22bbc22d85990b662bcc3618043013e58448fe911705324cec23a8879115622cc44d86710c2e040c55582b7057629c452483890b0a188c0fe8a9715d62bdc16683b707921ea407780f3145e1b1407a874f182a2b52081c29908ea03442cc8aef0086116c04f85b315e621e4459889b0ce222d494b87e711561b0c8fe911702062bac310861f14e22bdc15a919f14922a5c0ff82cd107e0ec43d4822b150a0fa40868c5282070a6423a80d10b322bbc021845b013e16cc57988791166226c3388617116a4a5cb0891fd222e08c453882b517a20e243408a97107e0ec454283e707d2035c93f8a0505e606c4081423187b2185c577829904e2188c1628af7046208dc8cf8597152e1a0441f958c81a316cc579804308b6027c8fe829915de034452482b5057629c4555831b0eea21ec2d385a115ca2bac2a7927290f72bbc23a858515d6082443c88b3113619c430b859490f3519cacd4585840218842c240d195de16cc579804308b6027cb0891fd222e0a6499d84750116085c18f85ad01a22bac0ff8389152e0b3443c82b714e218841db85850ea21d6c3b98af715b60f2420782f70cf303cc51786c50a811616338889910fa22bc2c286790db121e688b804308b6584410b808b267647f404f85b315e603445758aef0b5a2aac162877510f245b43cd8535213e458481f914302e2040e0818a2e90f32bbc5798aab0eea0f4c1428af70f2a187c8f44389a4960f2c1c440d190f6515418f82170d86247c14c847515de21e418382f50602084c108924b019a00bc53882c524922a5c50280d1076e103c0d082cd150a1d44517948728e921e62c985ad21da1a042a78ae503e22a1493f832310f121ee14c847503f607f453882b715de21e655587750b5a49842ca8ae50c2e325cb3045b38b662aea354c1f121d916ce88b9631150a0a642d985bf2a0a1aa457245b3a22e58c4542804323fa517414c933b08ea16cc52482b505762bbc5388aab0622491c575862123b62b942cd889310f621e43fb889705c219c433783e11b29491e9398681248d16ceacf85b315ca16a457745b38d5a16cc57585a315dd567eb188a8521da07c420a8ae4aa0b16642e285bf0b7229245728aeb062607c40ff95b898a7035c50246c588b65844021911724962a5c48f809f23fa4cec0458aef261a122429a8c5315561b148a487630eea2bdc57992bd0dfa24cc3a486350589314e15b82bb2a0a56d42078a7114922a14502830f065e07f40788af30d86579c45a94750eb612cc57b84f715a91b161a88a8501ae58c45028af303621dd4852410388b65844021834f24962a5c04f933b0206567c5554103859a47f414c834f01160adc15d8a71149207f41db80f30206314c92481a309f314d498640f395de06940d0930d014e14d427d84f92c6e4f5c57b8ad5061e2814362862301e5567e1a8959b950a03845654c53923e0d3c17b82ff060e0c2c081840f18a62aac34083512b1b49fc542558586020bcc11e557f84ce47f2abcd33b214955d601e9542a8af520ca648feaa79b18f431c82110b254be63da9782a46f00cc9cc4d1f8092347a5f0c8d717af11449fd4bd584b2512224ac495092604f2452c093029622921b8d3c90f5a208ca2b436b88ba58421b3c36706d60ddc1b88c1a86d70d9c5f0837517a90d9e1b5836f06ce2f5a907c87d1131325eac4867089ff1dbc1ab83e709fe599260cc6f10e2a561497c4c158d1e1a4425483070b2d25ee192964e8c6f18dc91b497585a60c94186496987a64f324b0c763192d0dce1b983611829255e351920f28cd254e4a9896912ae0a744b04969854e0a6c4bd495392ea254c150896886a70d4c1b68365183155ce17a8307024955c6ad394c9285111fea1494c908fd54b610e822321d9312e3968c4aa8a3092ca2851d78cba475a909c6612e89072e0e59212a1b314a486c4e0b88e6382aa31c0c528c54b9e1dd92e6aa33014cba54497863e5462080c101092d35fe5d98d7e9c2b15b470a543d811e50f29c0d381083d544637e8456aa0f05bca7ac525098a4dd4aa1957910b553c62349506a9bf00eca13525383120564266943324a551b6062815d099a05b409c544b89ce4502a1dc04b0e7a03b631e863904e215ec07653f988ce53d29eac53726194eee238808710014e8600a93fca6ef02eca8e93caa65314d48a052d582da05e42829140a5871ecc3db882d104a4b142cd841ea337057404e4e13908a384c4214943928658d288dc03d0cce44162b08cb2a0af00d4aeb4f9d883e)))) (q (q (ReplayFast.packedGroup 6 0x2e3c5c9875b172d0d6e1ad8b230eda1d545c24b2397261dcc5c14ae995d242dc0a3905895d3054c0a6901c956b45b41ad91d722d128de86e8ed51f0228dc2858529091a47624d1c9a3138e2cbc2d08b30938f16b4ac349a396662e342d18b8a92b71844b8a94f883430f1c0d0449b89361c1c34d49058d960f2444848dd878a1b34108889083432b940d04881878e0fccb3691b086ef076c092435f8ab62df459342438d9a269444841ad864e528cb18835f020e0d7c6fb82430896035c19394a3121a115493f867f0cfa58c42cc823505a60ae415d863b06ee2c1c46e81db0812122c21b88810e92271c0d69149259a241464848ddacc623721bbc599195201d455a435f84860c9ca51890d08aa49fc34096310b320b4c1af82b923f65bdc8fb435f81ba256c2d589b084870c9c93f86810cfa035c6fb96312946166411a82d31346224420283c91656090c2c9837715d230ac5c38c9b193a327c1af875322912ba65918ae286ef0ddc8a48ae90b3e583a574cae90b562f343a98bce84870c9c93f86812c62528c2cc82430b2601d45b1cab518be316c2d08c5c956b220455a4b2b864e58c4a51859916560aec121807517b12cae193927f0d0258c4a5185990b26041a4d1c32724fe19f406b80cf01b637dcb1894a305a6268c43d89a5020d0dde5bf836106ee2cac2d58b6296ff2dfc1af8b350b562e4a5bfcc2d0b3e2ea2591c5a514812b968db8136934b083459149a386022b948fd8b070b3210cc4d1888113492b960838211089e11143058ae496fb16ac2d38962964f25944f485a913b52b9693596dc846b0c9c1e18ae524fd041e0838bcb194208d464d4b2384262b521ebc15304ae1c4c1eb44d789ae2b02590cb2119e2054c67f4b2182a205546bb44e787864d62272c4e509ce2df42758b8489cf13a42738b7e89cb2c8c59084e5164d2bde02c80b884ff016413f80be95d703744818ad495cb19fc9ac4207864e0b4c186820704062b5606d96a090f7081c43d4aa5901649da54fd39f27ee4fca464c8c92a912a6608e9540910f01fc00a888727412a4e26093b29523181c393463588a21424955863507a614d43a44a8f80722382543c03d2d851e7e0ba84c108ce14a43e0884510d202c43cf960895075b0c000957094ff14a453ec1510fed29d6291870b2e3929c623695a32876127c22893a894cf176c05d8287210a55f49a9863d01aa182a076c04b08da03b2532c6e1248a1aac3054a39894a3dbc9534a37a9d205449b24a2f88ce05bc9f180ac940b00fc050490182ea2f92467c46710422094902882d108e520cad184e708f121ee101802e90f31a842d386d8907f1bf43a347f79b7e26423c6c5232a851e2e2528517096d1ca62b28bd484eb00ec13a46a9811a48aa351c74107a21412256c0b900ae12b233cc6a328ce517c45640d181a219e438986a88def131c0b893328d8b4a9c9e092308d53010ca2e845b2c22034433c933b0d52116c820870f22e213e424591630a164544095c46902551aa638990a08cf3445c99d9097222e116cb0890370086445c068945d228a116c04f8141098a1c2c292914909f2450489e817108d25d3c9998869001250da33bc5a90d5116ce2a981ea8b0b1a5434784d28ab3572427043d7a4620efc413843f26690efe01e94fc871311a46d942e3805a07ac34a868f0ab240ba170c6950d021272122c5a30b362eaa11ac5a3178d041e0838235178a16745e442358b56169464c410d992e1b62083c5ad0b42169c5e14103ab121b62068c45b2c22010c88b945d0116034493a8103020e0432118c5bb24e504363938299046208d4394810d1236548211ac6ab0d6e2a0a118c7270ea20c4411887290d661aac54a8ae3107e0d4494782e084631c9c3a886eb04620ec441f83512942205a118c8f52a4103ce30f80f2820f040c1ec911700865174393875108b6584493a809f0532022c08382c5046a09141188a3728ea22b43fb82e303e22a3c35987290d1e15da122d275046a0c6c12283b1076a29cc54c86b70dea1ca2122c7270ea211d41228a3511e216b41c487290d061a7434086d91166226c33886170bca122c22b853509a50e264789520848b1b44393875108ea035c35b87290d1e1bac37c86f70dea115c24480211246239c03b85770b5a10cc2e480f30c2e2f4211ac7270ea22a4c48b823115021adca90872884630c6c118410782060c6c88b804328ba1c9c3a8845b2c2249d414c897b020e2a4c1188a80820f445c4bd81030636010ca2e87270ea2116cb0892750532041c2cc85a724e22a3c53e82318d462402083d11712f6010c8fe82b502060c6ca2e87270ea2116cb089275053211d408382310f021bd424687290b7a1a7436c88b5252e08d441f8a650b0a29fa11aca670b0a2a42118c31b046208d44ab83511532188c533423594ca188c54342318ce2226444b88af25de1b64a33867714ca0efc5434107a22e040c1ec804328ba1c9c36882af020e1e6488b804328ba1c9c29a897b23fa0ad408183d908b6584493a933b091210cc05b81a307ae08c4bbe936c846308d41178b0725124cf2083c5b30e4d040e88b804328ba1c9c3a8845b23fa0a6423a8103056a0aec4bd8a69154e29d40838aa9062a08c4a33858511662a9444d86710c2e188c5568781091a16f412242318b32169c9388aa2820f) (q (ReplayFast.packedGroup 6 0x2cda19dc3b7067501b6036858a934b1bcc40492ef067a38044e589a5173d27fe03a8376934b049c2718b5c8937589424d40a580e22ad4052495387921d2a24dc419088a256c2bb420787921e1c209407181ba01c20d6c447078e0f24284407181b605241c88393013a081c5c28395158601c424d8f1b0aca3c2a038c32702920dfc1c98391170a01c410380db013a2b0c0d682d3019e068450981471e0a159477a41ad9a2a159467a41a1acda375c0d087ef089a06b249dd27d049a3c8239ac03f01390cfe0a88e4c840f0c9c39a81db024a01c40a483930722295439a81db040e2e141bf832705a6036c067833f034259b450981511de6096472645d1878e0f14a47433f816e014419f83f10ba227fa19fc0b708260c14b3b420780e2029635886c902920c9c16996330dca10041f88125112208cca17407182920e4c1ca832700e21ac4372879109ad020e22d80a480e305241c88a55067e020c39a8b8502920e441c9837f064e076c1bb854700ea01c4afb842b019e49f41f680b70582254c57288dd121a041c54a8bc31276081a4a9c0b705822374083800f16091cd60a48393072a135a19fc14907260e5419f849b83b6135a19fc29901062e140a4839107260dfc1ca8327024a104c06d80cf00ea0ebc1e383c9078a027409b833f1432135c2a3842b09362e0c506449b952a2b1c2d38ac2867f297452f8a310b5a0cfa041c14907260e541938401024a01d403684d702920e441c983270802036c04e80cf07e20ffc5c2837f072a1e2424d858b020e43b40418953089a1cd4a918e251f5e343239ad0ed24922b9439a495382920e4424d858b020e43b41c980db013a0dfc6eb87348107020cb2e89528b17052417380cf01b60e441bf839505a61b3446e8891041a289422a87070fda269224dc14905ce033c06d839106fe0e5416985c929ae2374448858b041a289422a849b2c4a26964d289530105115622a9606944b114c226802e8ba317448fd85c6867f29345308a4f14be28945318a310d3e1d4c19f4a1995e6291c5718a190bee07bc8184bc39b1234346af8e0529be34e2034c06924f92eae0ed941e975300fcb374ad583d62b5239ac735152b2a54781815120392e1e1849712970b05241c883950c192a560a3814b1e3106b602c81ac945b38ec7a782211e45135e26b8a149433287454a812914591cd65048a1903de282a0d6c301061206b2309c445089e184a0d6c08d2a4649220a4c3272c9e05220a7c91711da0a844734149835a0c9c0a4814f0602102c0ed8b84867b0ee419e41ad8292053c1938301081607540d6414f81ae053c0d6433f8de20b3436181fd063e597c455880925de1ea439a8177067d288650f8a210ea628725c1c29b14112ad62df963289cb16b4b2f42358a26143c854414f89ca0f1c11a81412cda2e0c0ed8141029e112455a414f864e05245c181db08221e3c8d8814f29462e1c5c9c45d0c15053e5c181db2362053c0a485e704cd2e1e8a28153029a407a5c2c0dd09ad2e0e06e8a3709af135c5654b7f888e1412440cedb2281139619381490816224411a81cf03aa59b40ed8507251224142728b832282354c08e8cd30d1622042698b7f267634c4286913f25aa532a5c1c14d1a99139628386cf09c92dfe4409537267600325bec0b905192d760e78b2b878e0692591c0b7086513962728dce8343073c0d049ab8906151a1fad4811f0106f659187670ea62e420a4c14901ae06b606e8a14829305240a08235019e59b409e81cf088e0fd20a7c141165505264d581411656053c0de81ad02922cce08e8432840f0c9c44882072a560b02597cb2f1e0605347ac4b2f82aa450a595c0db01392206595815516b9053e44083272946053a595c309060a33a40a68cfe964f051c7c848819356050411a832705a649fc06d867d013a22048f8414f829e2ba6b1885c8829f053c4d5c14115d226ac0de926b08b6047421749ab864e528c11a81ad037a2ba40ed83f3039e102459382bb135604749f58b2b166605341938f03165e33a2599c1bd035a33fc7ac8891165f17244d2937d085d2cae574823507e6073c593811d048e042c0aa814b1aa639a4448803304fe411c7c84b27828259b2574c141046a2c9c2238ae9019e04f2574cb270892111415d89ab035a0c9c1698ae9294649fcb1894d70d0217244d297090b2d2c9e0a083f5156b49ac8d843f5828208d419382d3019e49ac4408b2107ea22424d5c08f0116037451b91b103b626aa51bc3272c9d0fd6b3681cf2e2606820ded39b0d76035c358867d035a08d408582d3165e12340de83f3039e54f4448966d04fe28dc1fa8a12946f47c42e843f5a1da00f41fa8a37029a5b0c7f44a379ce23e5c29095b087eb44fc0a6906c837b2cbc06b80cf01b64e6c35d86b10d6e19f40d68235064e0b4c0de83f506b72cac09241bd891a4f5cada966d06020f2459382bb0ba206f4935826108922ba4b848ab4837b56d41e483d9021622041ad81bd146d2cbe9cd86bb01b6035c358867d046a0b4c59785d1057647c4593c09d164d2cbe0ed939b0cfa0c9c1698b2f01a204940ed8b2b07ea151a597c1ad03b6035c0678235064e04940dec0b7034259b40de4b2b960e50ba0dec1491425053e46e82c0829305240de8f028293052482c814f203905260a48143216d2c9e4408a129647) (ReplayFast.packedGroup 6 0x2ecc16a82d900e2383c69b80d11a0e00eca138d5b2d6a2b92038cbb300e215440ba869905fe12a46dd80b705f606a434b8685076e340caa984a50aee367c70a856517410ede0ba85532aba0eda2a9cdbb02ea1a6417f84a90856154caa983b68aa736ec34b86850ade154c6d68e230ac212945d0455381a2342c252855d174115466dd80b71a660344672407185fe36ec05b8bb30d2e1a1417e82f10aa22cf46998d3f08560af42c996a30bb6116431c863b00e24a0c3c0860a8aa32ecc59e8dbb016e34cc90482bc89cb130426d8865262e026401c8d9089af06148fc449b85aa0b6426695c088971cf470b43ff828605bc50343f1886a2c021ddc4c126650ee60898a02876f341ca218a9286b710acba3433d826a0692193c2bd1a210c561479352846b0a3cb6d422f82d2570a112c269149907ee16982d9191507e618a8956837b15b46e44177976637220a4ca8506a22a5a06ec52d2275036e56c8adb0ea62b72067c2352155029620c844f048501c6215857480db1c1c3f6406b82920e4c1ca806b01ba135a035c0710d7605241c88395064e0b4c0ed80dd00da02944ff80db019e06f45d5806b03f205dc22581fb088a00bc2098553002e15c20fdc305093616cc01741f9860208bc20941bd83b601b40fd81db064e01b405289ff02ef12242a340a580da076c03886bb02920e441ca8327014a0ddc0bb8547034310ac20a4177935618442a3842b0aa215d2052c0710d7602942a7857700e20c9c03681db02ee104c1e280a50a9e0f24180822482ef0524169832703b60fb40fc86cf06b502960a481a102ee076c052839106fe0e540de41f98292033c06e80a500e21aec1c8839505a60cf41db895b25ca07e21dbc1db00da07ee22c8546837b07ec0de433daee6105219dcb0313a10b363a98a4a848711143088576844b52a42cb41fb8122173c5d890ed03f609648b441bd814a01c40a485cf176206f479f41fbae2a375c54a41bda02610520d0c1a102920e4c0528a1c834305241c980dd165a05241ca8393014a03740d088dd134605dc5bd8149072a0e4c05281db01ba090c193806d078a104c1bf834f05a606f43658905224a07ec3a486eb044a1d9c5bb4225863e0a641a7965f116622b43f38875044a1c5412c91171e8906f612181bd2cbe2d8445688750b162e441dd8aa4834305241c98a0d014a05241c9837f072a0682121c69f16f506861a78a09143e28745079279101a22bc24b8a1a82ef05241c88393141605241c8839514c201b40ed80dd014a05241c8837f069e0c9c5d18bf517b60c7c378817717f21d4c0d0833d1c022e6c0a3814b078e3c7c88b84128343202c46589cb09c615020bbc0dd02920dfc1c88bdb059a02945fa86c300da0d3c48291f302ee07ec5f68b9b07720cf407a87a482ef0f2427d874b06862d72036c1db01ba02940a4839106fe1d441ff878902ee01b412181a106761b341db8ba317f22fd45ed8bf3092e0eec30f964711550ede1c8837f072a0d3c2fa84e51be218acb8a8dd71aa10cee0d08177048601b43c4814907e20ffc3a881db01ba02941c8837f069e22440fd8bab00ba0cec2fa84e50c560edc5d38c27092e0c7c2d692a8876f1bcc34f8c85076e380463c880b11ba232c9488c0a8de71bc438a8c1911820eec4578c85092e2ef2315c14702963c3c80990ae89cb0a9c14e8bbd174e2e9446e96530c3e2eda19dcba317f22fd45ed8497063e16b4376869f077622ac45988ad25de1f9c43a87330456192438a41a183b60c9c092832702920fc416991fb01ba2b140a4839307221cd403880cf01b60c9c4ff83f105a605dc121806d0f121d440ed80dd014a1aec1bf8395069e0cec44890b50936068443d8a950b4226c219dc73506762b3461083b78776187c700880f2a250cee0a3814b19e1090e0a483f107fe03741ca8327136626d41218bbb01b6033c43d8891047a1a240358ad4848705241a7839503b603743a8817706fe30a43c48c87134a1f840528c8307222fdc03683f1064e0a9c18f85ad024a017411581fb03fe22443668c7a80db05dc3c4875101ba02940a4837f069e31f403688ab10124bbc6408c250de638044e5833d024e138c5ae8b9c80db0374193806d177227fc628406d82920e540ed80dd04861e241f883ff0ea20c9c10b81252cbe1694628806d18ed090e34f8c7e82ef1e240a483f10ea203741c9837f069e2d841db893d172224fc0bb8b512ca618ac1218b8882ef05241a783930ea20ffc1f88327072a0dfc05280dd0f122d841db8b8d17222e3c378817711561a7c46e833b166227fc5b9433b938e597a0bbc3bb0d860b3440492ef067638044e5873316a2049c271861716ba0a3c59281fb040a05dc598831f0f510ede1938149072a0dfc1c98391014a03743a8878916c20edc5a48b4b169a1a7c37883bb09ca22ac97787332522187c59c88dd168913965a484e5165227fc5a043b7876e05241a7837f0726029406e875116c2293c2c5c6f10bea1c5434f8b78876f05241a7839506fe0e4c1c880a501ba1d443c48b61118222ec46188af1012226c1db82170b16293c378849706762d4c46e89a31431293e0a480dd07260e545bd4a19854e125c2fa8b8b172a187c336458b9692125c5a543b7917620240a4834f06fe0e4c06e878916c20edc1938149072627fc50943b7a5ce))) (q (ReplayFast.packedGroup 6 0x560471745498a9202642b4c42f11fd152604c85492f3244722a4c5492f32444a2a4c61311fe113c22284610a9201d4473856912364fac2df81b311e2243c48b860b03e21984894456991fe184c230854900ea239c08d85992f324b2412782a5034e23e403588f08a9323fc2cc8019004201dc46d85c30b8a16f448b890f1236244c33085490d420c8436c88b310ee15a412584b51241184e47f842d0133026448143ad8baa54cc66c4099a6762edc00c84170056127435c86b50d7a184ca07809926fa076c16783ac813345240aa80988c2705040b28099a29200ec20e882b262e25ac04c824704b6184c8774bb7976e006420b802b1ed2392c024803717861274a07947d02162f8a5e1c141176e392c7b48049088a2a7c85c8f7a977b0064010961c97770af412f93c6976f2edc9be81d70a6e0064010807700f224cc20b84a711b6246c2598906976f006420b802b023a58025d5c04123352db617b92de96cb53b4ac84b3f96da0d441b48b6496772cec9688b3e974f00ac09c838b027d2e9628c812a9747039c9ab80e2974311649934b9f82a62f9a5cecec3299256ba5cdc04718d92e2e2608b8a965313045944b9588c635ba5c8c66322752e3e2c78b8d8422498431c4b8b8a224f12526d149049e44ea37dc6fb14b928c652e8a31054229325c4c3010b26266239fcf09028e3c7a2c8c3010e7e1642587c331161d2e161ec82ab23fd2be657c84b517e92e0e26694ac9073571c41c4b7b892612725bcc3c7078a4d4a5bbc3c50572104a4abc2b912ad154616f855123e92dce3b782ab07cd25ee1cf897a96c30e2c2a948878082221a5aec1d526912d4e19582bb08152d361d983e696970c8c1c8840a96931884449920f0ce11ef63de8096968b50d405f48718046004c07140f181e2579a3cfc3230722103208bc11700d51876979972e842318e4108863c8aaf155c2c98419005d186e2608467010e14a43cf956b0c3a186c058887109e12d0e2338e1308f92d062ed863880c314ac0304b39811237ca38bc7170c152cde8d482052ac52cc612395f700d324ec0348f40927701a449d4b2d888e121a594c5112ba52c960c89338961f081430c4b0190161082572c55d27552b6e2338d6695ab2b6c56c876b15412b36a9a9412958b198412994b6956b10046fc418b83165aba558c5d510012a9610f93948f171b543c54a978e1230c2549c4590c1d2a1617b82f30351299e9f3861094ab113c2228263149f28743084a1f8d6a127250ec7190e421fb22fcc43f0bf1286e260870b2835286601b949e941f56145a14a0d843a00d43df4a098c22183c384855b1f39281e260846f29b5280e2ed845914c902b623393bd015927fe401880529f613724e8c2612cdd272e26093ba938f119cb61955f0002533a4d9c03529c526c62668138935b20845eb893e9357199c32c912d2aa64512469d3df030a055c46949a5a9065324b3d495b8f0e1d224abc32b040a08f249fc821104a235c423850b1fd524f622d94c0920b132422b48cb84964202461d55b0351152e352854a91833024b218c688c6711c4139872f0c6522eea0381a4915b5a0c9fb939e90db14849b58476901f13049cf836f09b11efe02393c90f7e487a406c42b2ab90dc6110837090174fd441448098c7a15542c947fb88b25a8c53384888fcf149cadf47e1ac3e02e2399c733259e20944238bd321391ea6b618fa28f4b00ec0a5905a8e674b3c4159317007614843fb96c3012605043998fa0886b10d45584733a5e24052379ca0914360aac50846e78efe542234cc3c911a11a5e2079637078604ea315c3d1274d18661e8974c8b9f1abcb5843a187424a622c5c393296115c6169806b07220c1c18592692691154e09983448aa321dc3fd4517907e4ac430844e58e265ec222ac43f0a1a136219fc4a5087e10ec28a833f10da13b430d86252b2252ec211433f894a10ec41988490c31014e19f805500a65dfa19fc07900f608cc90143278a2e3f9a0bbc46708ca3bba039c1771b76034467b803b00e601bc6dd82fd05f60bc417f832719be0af422a81c11c0e48dc05e8e1f0f5a126c3da833f2a4d115615e803b05aa0b4c6ea8d6328fa052c262882b2f0e1e3498b87091c5602642048247074e4852193d6b5064e00440bb806f1b761a14178869905fe0b4c24e80e70216049467384552d46074405c4455a42a05dc164803b08aa13940aa90471a5d139601d91ee88ab48540378cdb19a214340aa84e4864f1a1434c82d305b233ec0bb806f05e20bfca299767024a075cb514177837a01ce6dd807301a205da16bc75b161d05de6dd876519ed041e2ea8473108101ce6e48dbb1766019c67b8de5176501be0bb806f1b7602dc08380731a560b5c6e191a11b210b5e0078d0a820f10ac90486970d0a15dc6dd806f0c2e1a5c17e842b04725aca039c0d11b7501be2a8856d00de3722038c599001d01be2a88dbb016e01bc904848908b60c9a037c0711b761a64342849d0aa21a5c17e842b0b2615d403780d10aa501be34282f108561b9c34b82fd0b2602dc34982d705b20af4007845918c2041c039806f08aa183c940860a8aa7345c6858cf31a221584b5185db08b226b448692bd0c7115466dd85e70aa202dc15e8cf68aa336ec0688177997e05da1dbc7130ab101c665f8dc31ada0bfc6dd80b705f6) (q (ReplayFast.packedGroup 6 0xc141e1806c92df02544d089b50eaa26ba078c3d9012a03c44b789a1136925be4b789a1012a1dbc4d749a1882e26824f5c38b233d25be4b78094939f0f54b4349cd977a10ca3d0c4170f41272635d857693431abc24e499d8832266e35685768b9f1aac37a87228577025400c802b01c603ac0ed85cf05750e561ca92389303113c4b9c3c52ded17de00c802b19190d7e2f8897285bb27642fb89ea836b0d7c0da422dadf65c62113c22d05d6089a0f6c2dd03da07bc4c0429387aa0a4a4c7c44f088a1704305496f8ed6246a4b2c2f524c51e8627b84a68b47278c2d389d6896b168c25a89e88b3f166c2cf89628ed31d4c48d45a58d5a15d225ac5a512c50fd62df88fe859f113c226832f1c06103a078c0f113d627a43b5899685770aec4e689cf0ece272215dc2bb13d61dcc4f842bb8eda1da44f440f181e226743b3899a81e31dd43b789f08133246c3b3891e812b25bc8aa83f50576025476c809922764f6c8944099857625bc04a8e2d1c5603c416784450832008415e80992492362c2458917178e02e204cc3f512de02548aa80991795025615d803b059e113c222860f0ab61e8415d84b52276113c16784450c2200eca0980951b6e36e450e8a4c896b0a64039844f059e1114307855b0c220aec1fa898f096a338c74c8a1d13422dda25ac2bb0076113c16784450c1e156c20f882b0f6202f48aa40f181e212d44b78ba71f0912d65e4896f059e0264227844512ca43747138e2923ce293c25a496587ea2f2489d803b22aa0b3c227844512ca183c308855b083e20ac98b87b12b2e09f45268ce319c228724b2c3f5179244ec4b791551db2088c4b293d897930fd44b7915501322f245d38bcba3ba3b64a7090e0979325bc222841900422e9c15e92490172245c96b848b178f2f448f58fbf0b152e9e16793c696ef09d48a4496f96ee1d944b74b7781e22ddc2b28f3296ef03c41fa8e4b006e107c41587b101e245541fa8e4b006e026405e8f1e92df03c47a2913b04a60b3c47543f587ea45524b2c25322e11cfe24f9432896b293489d82cf013212d48a443f587ea457c39f890780765cda25ac41112dd0fd607884190032008425a913b2aa20fd447f8bbd122e246c2d685a111ce49cc48944b5859e0264475891705520a7415388f911da239c1958b7681fb105c48d84b5095e236c07e890690ab00b400c80210056242239fc0f101323c7c292873f01e2105c48188ff093a1ae4215890f1f021584799473f81322f22167c2cf01e2026478f8f6912061cfc72580371ad602f239fc2cf01e2026478f85251ed2259400c8417005612745e5940f0216237c39f8ba702da3ccc01e841d10aa208425292051ef6520c5e38ef0979705040af8f0929ea541c0b6932b1de12f260168019004200ac5e44bc783362e9e2268ba6978719843de4bbb898a5daa4c4c87f0c15259615d824700764524bac898e8b4716842d18964903f08242cb458b9226187c49142bb9e8a03c6078915f01320aec2c588f9088a0064050809f28ba586a2c5c2bb0d860984131858a8d87111400c80a08c471ae4075458ba29244ec1ee95788577034489d82bb22e243cc3ef8eaa85770aec8a48445298115264bf835d13110aeeae180992bee0344b0d913b199655e20dac9d912ba16b44ed40f18032152489d945d0a9244ec04c84450032028404f825d229203c42a98bc311ea23e42c586c281e3152489d898f088a0064050825d22922f1c476809f11c606d447a862311f20aec48b88e703fa03c4361c8f106ba2eea078d63101ae37dc48d88db123e1b0c18f849701e222d2311c1b106a2207a0dac0990a9244ec4c784450032028412e9149178e11d431181b511f1207e46d80d711e1188e2228019014209748cf892311da452422783c3122e18f440f8623123e1c4c8f541b591c600b400c8021005606d45e4c54712112f1e22280190142097404f82b711f22f0c47181b111b6035c478835106d223d4b38891e9787111400c809f0aa623d41ab8bbb8e4e247a4c7c0992149249e4cd89270966263a5dbc6cd060a0c2436592fc9687111400c80a1072e027a2a4c549122d1a862948b428a93455433086551372152435091ea8a9319542a4829901322ecc52a91490822332c84949b988c25d92490d3fb10851a863308299013211d422790e1001a403c9fd93888c2723e448f836911e11526227861281331114936809913723e047998bb728f502664dc86a10a9244ec04c8019004200ec49097192df602dc1fa821717862f1c3268bbb239644ac8a492c309dd2f1e233803b2b1e371c4218561105a444cb05912a978740447fd919d1f8524864dc85492276026401092d7057a5c64227841900320084b7d927312412ede7b489b91f02152489d8021104220b45db8ef1016e4b5c72596ed1f0d2ede5db86a09373152489d8099003200844dc8568976f3da422688cf127e3dea4dcc239276926862278445048e095430891491bc22872490c63b056a4f1a350c0990d4221de2cc842d11fd1a8604c91b90d423dcc2a4913b082e0084a40800f085e53544d091d28d4311149364549813211142a486a124da3dca350c44524da152443b8099082e1a847bd84a70a2a129429e89b88d4315243508e4b1e6600f443b844d281a3bc449f841c90ef11149368f688d43026402e85688c27) (ReplayFast.packedGroup 6 0x567227fc6c90d961e52118c58b122d0686102844f00422df49ae9581161d036648b84450912036421985c51236029410280f301b208f4187891f088a122404a84330b8a113c2e1860b12ce08c43ca83d30b324df429a84750ea21b64459889b034249443a78617070e19aa0d0c0a5040a03cc06c823d064a0bc448f84450912025421985c50b8608c43ca83d30d96106420b86bf0d361cdc1474103812a1d442f940d98462105c9be891f012a14d425380a5040a111424480d908ea1d44079842b00ea08fc179830f06660c943ca88ab09fe0684b6c85e70e9e185c0ea891b0a3a040c335451d8b4226f4259892a83ab27a40ea89c089ff029410280f3088a1224215823f066603649be891f012a14d4227860b0b3613fc28e89e88b37166c2d1c90f0be2245a2cec9db125212cc4dd459b882e129c8e08ddb23bd147627f89e10b3a276227fc5a30b3616844ed4231a6fa247c04a80a5040a111424480d901e6113c1e287890c720a3a06cc41912dd029622780d90c7a08c4079891f124623b448b8913012a1d5494888cd10fa22bc449890f06be1e543c9891b0d3e168436c9467064223c446d82d30d76076c052806d16950d7e2e085a481b303641e480f10e820d7c3c2891f09fe23e21afc6cb01b20bec20c8417079203c439d869b0d5e247a06cc91f012a03643c4878706bd0fa689882731f9508c620c881e81b3247c04a80f3089e00b400c8021005623e4476891705460fa406c84ff04621e1431d891326fa2424310918d0a3a464a27fc8ed122e0a8c1d980950ea2113c20c891b0d3e0c6c27f863b0412164c2cc85bd0b6e1b64ac4866c89ff0c6c34f80950ea24a3447a835709fe0f9c487881b2d8e22bc48985a10db1036647c8917054601cc04a86cb0832006420b80210e72256434d86af09f6238c0848569035e01e446f80d912050fa647688f9122e0a8c039891f012a0fa408488fe8d5f02543cd86af12050fa647688f9122e0a8c1d9809500424924079844f005a00640158955056a0fa43cd8909046218ec4898621231a143c8c943e9812a1d443c2891b0d3e0c6c1f4881b115e21dc36c495581e63e8485390ab12aa4df43d08dda92ab03cc85590a927f2429a084c9590d960084015842d085e255485a807509f613dc084496f8b7a164a4acc53526f925569be879b0b8a10b245ac05d086522ae353869f130922662228019013e2d0c5ae48798d7615d21afc02d00320084015835e90df0284339c06911d517ce48d88f506361b641d883572cb622aa1afc0fd12110b7620b936285730ae44bc835f12ed0ae616e85f50be6277215ac53b26f903ce079891f056a08e415c85688cdb166448b80950ea2106448785c70be2165c30b866c8573166404a89170ea20a6422284750912170c2e285bd121e246c48985f1169219cc4768899057222bc47c831b10f10ad622282b50cef431cb8c42b5883203cc9398913122e0ad42d0859b1236169448742b5816e03cc20c9273123e245c2278445003219dc15a88eb014218442fa800f1ef919de4898917089e0064476863b0c42003c7bf945d082a47941c3c5f1121d03ce14c88e7123e03cc176c91b122e111424b85ad11564bbc176895900ba15a4244838708650bb604a875108320bb40fe81ff12de23b4489892317a2185ca894387892e22d494b88b3113616b434f831f012a1d44222847526fa122408686730a6a185c2f8890f0b6a162c3c4928d11f2255447a40f3812a1d4414c84450cee166448b81ef0ad211d49be84890f221e142dc88f9124603cc48941ef8b32239c00c802100ba01ec2df85b9121e244c35285f110de07bc0f888eb11e258c41c8838711f223d418b83b109fd21be43782268cef0064010822d2c6623c447384450032008448b8489086601dc2b986ad0cee243a4b7c41903fa07fc4768ca71225259e20c869d0d4a1a7c2bb89da92b30c7c4ac495b86d20d5c4be495984564a7c24b4955862e0ec41ab8b7281e71bb41da80f28b4b10642d2495183f654f2036c3c900d91c5e2ef8716925b02dc59b4905882e24121bbc25f2c5d0dce196837686db0db41b948618076107a103c32f040d1fb60219730812b1c2404a4769a70a311a361c46d2875047e08f8dbc8bef111ca444551a5ca2182207c1472a0d0abe36482ae83ef00f40fb42cf82a65ca2118c41904610ade04a891e81331da44914095812a25bc04c41d5896624b204cc1d5012a02644f441f3abce22d20eac0f1065e1b240ea8769083207cc167840f05f60c041e483c313021fb49f58987131a165c34e86ad06ba269c499840c83e703c419781d50ed202542278445069e23fc4e689330b7216fc9f586e50c161a7433f840d0792081c4ad863b217e0adc15e8b430aa207b60f6895d12b207cc4aa45518e163cba206c9ef12ce27944ef89870be20c4c1f7c1f10aa10aee0bc901483ab03c44d781d503b22684015801903b603920eac9af0ed2113420b81d506060bec1e483c7078601b41f789d3131a254428286b10952261c4e1835d289507560ea82bb0d860254206844f088a1844034440d92e21db44bb42bb83aa26bc197840d072e1e7c15d41d587fa26bc1979631136a07542fb49b587fa26bcb1882ba81e303c447c49af923602544b7c767122d215642a81d911bd1da64b7891f0ed20252036c44f089a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4142010c401056d0066013832301e6008403582b5003101ae46380988043009c19182d3014a03cc20c840b06060c04036898100d61aec35885970b92036200cc0a5004e15a400c802100ee046c035402d814a239c48f8027014a03f419180f3089e111448b814f054e0f144758b4b0722528c30585a3005a451447a836311be0384481402d888a0064925826b02b2027a013c91f012a1d44013802d0b32246c47881f902ce02944738917054e23ac07e814f078a23c448f80f3089e00841a781a106ba23d48cf8b6101722df4108829082cf009c081c0a511ce0bb448f402d804e029408181b5005a43b2081c027014a03cc22784190032105c010802b020603f448f8095039607540d3807702ce1b342c9858f05fa0c04108873726921a6c0de8622834f040c0d380a501fa006401081d500ee0cb40e580f3037a102c1e2814e837b0e5c0de41a7814a006401081d500f610b42228019013e0294081875101fa009c227841926fa1e245c68b8f123e245c48d88f1124606842c581a70dda3dfc7d7867883ab111433b41cb8032008415a822c8207156c0138445003206f41238103013e032c0798f4f122e246c05285ad11cd040e0528103037a03cc039855b004e10640a0839701e213fc3ca879b082a295406c81d703963c3c7a781670b26163c2c8830701761cf40d48ee11e9a05d44a289490b5a25320e5c247289106f622784450c221052081c0f3225a036408181a1923e23c41ba88de820703cc8968027014a106408181670b260c045ae861282cf12d44af89e10b5a278a081c0f3225a184c5ae83011302465c9308b5d079208c206cc0a5088a006401080770ced009e052802701b21ab400c802100f601dc2df857281b3111401380d9091216fc21940d987ea5c62013c027089e111430580f3005a03ec87d402d814a040a013c0a50032113c222860b004e0d3c07980fd065e588c04c879101b209ac04f81cb005a040e47388f103e2243a016c44f088a182c01680fb8b46247a016c44d0a0a0084016801900564484491890909d2238a06cc019089e111430580f301420ae42b84027814a03cc2278445004e18444ce80fb05724df40f690fb01fa1e4415b4027923e113c22280fb0912059c305937d0a161b2405280f30832105c04a87850f2203f4039912d0206068434d869d0db610cc02e80270b1e103406c895d12be167c2f8919481b306f44ca897f048a03620dec6ed012a1d4418b83b516e6205c40c92ef10ea544c38a861f0be2275a013c44f0032009c010802b0422155c31c41a181e6113c226844500320e2c38341678b7e1692081c0950ea2258c4c189ef132e0c4c35386ed076a0f9c40d8819257621d416f871503e2179c4ce89d881fb239c48b82ab11f103ee0528019004215a402e807b085a16642df891f0b7203ec47388f1121e168c48983130d4e0fba07dc96313b2260c4f081f10d4a07fc11440d981b21a9c189809513ae27140ff87850f2208ac20689930fca0ed440d8b7281b307c42f890fa814b029407e85e7123e03cc06c826f0211036605280fd0bce03cc222801904ce0282052c0fd0bce247c20c80a50d0a15dc2d140a581b202944ab820501e60cac11f83c50032008407d85c3034201e207dc91f0b4603f206cc0fd123e03641af85a281b3040c07e85e701b2247c04a80a5040a03cc20c87950f36329c1e980fb05aa0bfc1788685075208fc11e85770b8e01d43d08167176658842b2859c82cf00840e68b7c81f703ec17b81bd02060e9c052891f012a1e541e9879b01fa179c10280f300420a3405c84fb02cd06f648f80fd0bce03cc2f981098212245a07dc0a5123e02543ca83d309fe0814079823f047a03ec18641098bea23aa07dc91f012a02943ca83d3040a03cc146891f012a13fc07e80a50032008405c87e101f60b742e1838703a9040e07e810902060e742f380f3088a00642e0412788322722084c44f08320ae435d824282070c9416980fd0bce029410280f3088a00640109631047a09bc936809f01ae01e408183c51695040e06c891f012a02943ca879b07a6042429f40fd889e11142cd860b024e03f419294a281fb1114227859b123e025407e860b06be1e54093919f0a920364093913f01e6247c22784450b36182c1af88ab01fa06f405280950f2a0f4c30884ff040a105c010826516fa4d740d082dd0e6e21fc12081d5124e26ac08141bd85a60b542b68549227d049e052891f012a03f422784450b36182c1af879507a61064653879b0c2213fc06c8751040a03cc010834f16fa4d7416e8737024e06f41d482d50342075448d88f10a3a07e20dec419082e0b4c46c412789f6105c4f58127047e06f443f4127873a22ac0e6834f012a1d4417b8331034a049c49388f5076230620b3c0f30be609a41d4816102ce06922cdc0f3088a006443780f30b36111400c82690c4305a404f45f3888a00641c5c38b0b83027c134459b81e6099c2cd454992b615222cdc445003202842b8c59b11d503f6052820501e60cac11f859912ae0f1448f80950ea2113c2228019004203f43058611131e170c48d80790ae223c42e0834f070219e437888f48b830f1400c802100f2226413240fd840a0cac11f8957078a111400c80210b82027c5a188990282102c03c88550b8a03f22e0c2690ce5166e8a28f5b18aa) (ReplayFast.packedGroup 6 0x128c13b816d01ea05fc2c084bf09861f449bf8d4f102a158c20d466d8cd645dc7da466ba6aa3eca315c41101fa2a6a311c4cb0bc60ea2309c7db038d17e60ae8f9a8be7066c26685832bda50ca2e3c4750019163e38985f90b2115ce2278e6481fb152489d83e1225903c63ac8af0815b17445a94099857203c404c858f0b8e03f405644e5967a3cf207ec573009628bc23a8ef5167a5aac7958843099a481441688d724164b142a382710af6540a056c58f0572171c07880991e42012c51785291dee03f42668f432bc621140dc80ad09ca05b4aa38f3681fb012c7a180fd1e79163e2e380f101320ae42c785731db9163e23a80f1151a0ae407880990b1d171e0788f410133171c15c80990c2617ca30dd4eb21f1184e15c8a87037b012c51781bc8be717cc30985738aca15ca309c52908ea2a34ad48fb5108a200c88b8d471f6d17ce9aa85f28beb42d43f145f388ea2a347d945f1951a3e2a2e3c2b90b8e2a1c2d1c04b0a52515cab892e902da168a2e3c09908ea2a347e845c1951a3f022d2d533082a10c455945a3a06253ac89044e584ae13922cfc28704851646389932c8b1705741dac0c50223518c1da4099857256a442288230222029c025957125d202b40b694e10b3a48c404c94eb1d9d044615c859108c25d94ad488471262210c4168845104614a414c858b0c2e3a2402480371a3e5b040318111083d162ead48845104611d42c5806529c23a5a2c8d5a9108a26e42c8804b2ae24ba4056816d29c2167674994eb1cc516464118475001a162ea3e8e5081e303c42c8858a8b37554c79f4591aaa61184bb28f208b1703c42c582b90b1f38e44d98f208b17118441e945c8ae756a401e8cc88ae30fbc274456988ba098405093ee894f130425284ed08461cb42bd8b4080c3054c03040f188c20ae42b485db0a5256a44228843100620b42538991000200f4b9e80f127e63bd42bd8f2b27f62d044cc8edd0e86160caf69358894f404c22e82b92b52210c41688451046200c29485db08c22644000803d08365cf49f984a702a6450420b90268ad3118415c85690a5256a44228843100620b48098991000200f4b9e93f31e623c8c77a8f2b173a57b476e456988c20ae42b497652b5221343ed8843105a2114401852908c23cc47918f25173a054caf78991273e4dd476e816d00025cf479584bf084a3bd439f85828ad31184bb281ca8457211c4988049006e4fb4115454987ba4d8228ec71f0bb616cc30544e9ab0248941d444b5897e0ea2255c153164d129e2ad90db172511fe3f68a3706f9115e3849698889f0224a5a444d88920d7a222c28505820b141f6826c885305b41388428887b0fbc269401980323f52213c01910f503de00c80f688330064354441780325092206c01925790fd600c966687df0064a9043e78032548a1dac01928790ec600c921c8753006422b40cd80320332017c019005d08566fd82148727094c84a43918bb64fea1c5c57b276d0ae612282b886ff1ccc7874317a36210f215cc7331e190a8e32a8ee2848b426415c831705460dfc1c8803f28ba42041c5839304890e4601f945d21410dfe15c82a3007e517485090a322ee4202151d09507220dfc1514393935a48c21c8d0a126aa42021c5d0a1246242021c3d2b51b490dfe18b909906eb176c1afc4671242557a18bc2231f410c4e2ed86c285db1c3c29393692b410ba60bc80f28547088c15142dd8f9e04b2151d0c51f42428c84c90951d865324ad642238446377415c803f08ea0a8c9f8800c85470a8c15c847505ba003416fc01926421174354813528310b7615182b905ba11d456882b885bb11d45d982dd08ba003216ec019235251c401f93210176022c50282670bb656043f1823b288a0b8c31542b9844639e215bc03d15490ad6290954285474314bb29080852b08dc8814245919e4272121c6cd2a7d028696b80111b16028422495808463129478b422d905e48ec41b422b806e017423a88451086208c416841f0cea5b02114c4c51071088e01b97372131084e38985fd26364d9a106c68309a50826032909883e3055cb3641ef841216dc93041d59196565a0d4c0c50086510409c946303522a1407c940f05d2038a0e5c52503963ecc0ea90e908c211e4421882d03de408cb49956721d507be0ea90e903db14942308479108a200cab441d583963ecc02195610282057481184c5292e51e42558e8883970fac744840f037b408c062815d2b8643a40de816d02ea26c487541bd809602b20daca85230a06a20d3d4b9211906864b2829482cf00641068213005d056600c88d12a221d2a0a7cae10b562bb20a1cbaf24c22ec2093c4c1235904260a8928b2029040ea96918f0446088487c40fd88fe03ee0ba861a81e7143ca2b40f188c23faca5d842681c305a47f440d985ee1fc2052c65b0c9246ba04cce731d064ba472f4095973244fa036c27300d700eca00402d85462d32015c2512141009e3c195ba8033006420b8a1f120500862b085652329006601080272c66006401680a5123e245c0f78568804300b40814019804e00642f3812701f500660798027005a0064078937d0a6a105c253844f088a008435d86bd0c1646044d491908043105cbb04019888a113c0138019072218441bf802b089a0e4c09e8b43005a03cc010891f0212237c8578f510286)) (q (ReplayFast.packedGroup 6 0x3d612080f481ab1afc39c84590832176cac0808d00824cac028848b01aa02eca03976309ea1f8c39d8ba10a3a5c04017473b811a15040ac95390c721614939473988b248a420c473384e24f42383cb8d2db21a943a546d7948a29042d38a468d7b1b5c75040d584ca0352354c0990d521af43838eed01a24002383c0991dbe0344aa98fff0de33eec2b086b08d7b026405b86d9082a1aec06886bc8db31fec05b8299013201cc2b48f6d1c8201249168f288da71cf429a85048d97092487446a98d523f44354824701323f2ca9484592a161acc2ed8b8d0dea3b7c80995f70d961c92354c2470da6003435486ad808647f2354c00d0d5a1aa2369c2470da611743f446d7aa5a462411090f68da7091c35f86a92a520354024855b0d5e54b451646cb8f0210cc24246bf81323cea358c0991ffe396c7dd80490d611af621891d52232158455946bb9e5e391c7be822100922c1435746b184421abe01b9491083d1ab67978f511efa158413e46a980d2091c71c80d581aa4caa352c30124c2266213ec037273a09f206ac4592a52176cb518b8d01aa542a34ed1e329b241fa34dc2531d3519e60f18b0f03cd0dc622883708cef19544a746758002253a339c155228d19b665792488cd703f4553462d8e8622f22fec70f2289155e262977882ff177c0bf416782ce155a2e3c6d70da6222a1fbc42307ee13b22d1ce49016e3bba04cc0991372241c790458f8ca22b5a2c0d5151bf5158e12f954a8987476c3cd44a3850e090c9f0444b8a7a2b5a214c52902a25b7a203d4ff05710e1ea6c902486eb092c01c86690a4e2b6a1b8c04b240a20b4057842929050d7e1298bc2862717f4174c43f070d09de01b837083db00347f041df8c46112a0dec529057103d62188a3a81e7536415c409981ea03cc04c81bd08ea2a3420a8beb039710b455941bd81ea026423081ed037a445c0e582b92986211440181b9104651ec29485a321ca19642ae858e8397012ca80816324da0474223844904ee072c28581df03ce05b44a889a51b61072e0e590f084ef1184a3d803d119e24fca0e9162837b07b404c80f501e6118413b82b929862114411947b037a168a13bc16324da0474224827708c20ba428581df02da2694a4190fb240a210cb1a42e9882a012ca80846108f2210c9fd90fd224e484c5704277888e11844a1947b007a233c49f941d232107b607989b921d9072e230892108f1026622e926d0122026422e926d048a1184a618845104651ec0e540f5812203d404c82b903da1184a618845104608ac048809905721184a6196f51d4d03d60b181ed08ea03cc218846101ea09dc88b84150b4a284c8a28ab3029a15848188e9529b25bd45e9912084ef03d40f68475001a09dc17488b1243219647f042e988ea0aca13bc0f503da1184025950105d222c4b7a92190cb2198c5e99199232209dc89d42e99d361184b1a884510463a9c115c55d083503d607980f483db0244a0b809905721184a6196f52a6e05740f68e6483f70c4c311872481eb5d4c75240f38122166404c80f324da117422481fb01ea118423a8a8d06be08ac80394d91f3213142908479108a210c4018823089e20b423a8a8d1a7a34ec2cc84611322106c26c8001007a1094251854a84572f4c421882d08c2559a079c4612d2e02442cc809903f615b411580f524da1124ac093e102c6505472f93fb01e6210c7678feb0d86149c76c40f382c654dc02182e901e639cc0b680c5252908ae11580f506ea07ecba98ea6845707ec04885990132058c23084752a6e0034aaf822b1cbd0fde2bd96848717188c2b887250b1251ca0fdc0f50122166404c8163008611842f383f724da047422481fb222e08e4ac092e1133e254400e804505c2079ca0780e30aee142cb1884790b920e2c42141fb8122166404c83f724da112408e816303f603d4021846109864fec421847b08f2198432e850b2b0203b489d81e70792101c9c984011a8642d2261c5e708ea00343358fc4889b502411d970287ef03d4048859901320fdc93684490986113493644c3853201ccac093e12ea6394a1fbc3f70122166404c80f509865d4c74d44c38cc24de4230847b108620b4962857b240a520c0b6884509864fe475144c3900653649c68e651d561314293870b09b10fde2f3847507ee5d4c0068e5487ef179c23a937905650e1e29094e48567003472942778d861124936417f89960ea207ac0910b32026407a817f24da11748b7417f81ea5d4c04885990132058c021817f282a445c753811d035b08e4970899f003a0154170940f01c6165c2bb8ae882ff02442cc809924da117407a817f035a2e7489b41ada4da11747e8417f88ba171a07ac17f0122166404c816301ea179cba984751d52047411c899f070a25440f381dd0a1605b4a2b8a8d1fa505fe2f38475001a03d47e99139008602442cc809902c6369c07a975308c211d4330847b1096210c96d9205105a520cad1816d093e3aa4936811d0e6a54640ee81df048e0f64159821725c2267c00e8055070a038c1fb8891035a14f207ac0910b3202640b1804301ea445c04e8247070e175432397af0bfa1c4c2b290e481eb179c0488599013211d407a800d0cd903d632385d508c25a3442588950c5a210c4169205108a208c89a81ab010e012ca868ec329064b14ad1944d100a) (q (ReplayFast.packedGroup 6 0x2a3a40dc7e52a720ae240cc03d13f9205e213913e8fab1f5c3ea87cd240a55ba40ac009240d203e01d8a7e9017118ca7f480580821aa23f8cbff23b61e523f6d651277d1f963f285b28fd314a40a387f68fcb02547e48095150e439a2b3c55b0acd1f8697490488fa303f452847a1a1ce44f4124912e8e8700f415a473ba3b236648e647398ac2087c33286d51016106a213c255084d1be67758edd1dd23bc401e856119922e52365c1552dbd1afe3338b908bef05e44e345f5829a131443645b78ac23d1c0a590388b6702548a54571849644ba2b5c0951e71144e23184671fe5109e0aa8426896b176c2fb83a8894f05544b59235273d11fea6c8f9488af0e14072444d8cfa3702213c56128910aee38f8ab4842b4e4c091c427047d046e0078e3081ab014402085f481030104046805126565604bb1818b2e05005e11c801701023af4972811b0246480c8928214812b03542268095053201cc2b4809905763eec8098095053201cc22685690132115c7d4803d08ba0984a85808b24461acc2ed856b0ae23ff489f81530a26130450442bb88ae11341b5844d08ba0254130950b0116488c359829900e6176c2b585710ab6554c15d87c1104648fc04c8ea088af02545da844d8d7e02642268e1a8577520c15d80990f424322226c0950bb6035414c8073045a01c216ec46d00960b72116d58127c107ee0a68efe812b02642ed81fb045a022c22e9013089a43dc757803508ae461c1d89417075242a404a84bf2929115e04c81fb089a3abc87b8035045a4e64a0b90a8889b08b4809845d011607ec04c85db089a0ec41d484bf282e025422b8e91292e422222bd49b094d1136116845d2c221134a0b822c889b07ec1168099202644fc2ed809522ae026436590e90132129c750821d243628643d6855b1006115c5c9422d845a1afa0fdc22d0132176c0fd8f4b21ee022c22e9013007a49b489f90a902a6149425a954283f703542ed81fb08ba404c936844d05be057420b934f175206a426884cf2b0621fc5c98a1f08fd11360fd845d24da404c045804101aa02642ed8095089a56041d484bf0b6616dc37c805128e202eca4685f5aec617d237cd49b1f7516de6bf8fa928e202eca4685f48b670264253903b29161f044019374894f026484d444d813207ec22e926d20260254b75853f089a129c88a949b2191129e04c913f094e0f742898fcb264251c48108aa0894f02647d4850d094a4c84a278ace889b11340258a9e889b41ac20790c8872327fc3eb41fb808208b404c85db1e5200f41c8841d104220b442781fb1e2a14949fd8ee700a21aa4917844d1ed657b42c1973b04ca16cc696444d88d2129a0fdc0990bb64fec0fd439181323ca401e8eff098a0e444db8f1485c7176c1d482e30df21bfc30585b70c710e4604c8f2901aa00f46818d050bb61134773874308390aee0ba82ba845b0e4411646998d3218f2116c739013208b4854943f1d5d08b639c80991d5e43dc11688a72d06052c39d47cf830a07c21c8c5db01320e4496788a71042052c0a8904b21524feca9c8fda8e77461ca6c904a87231cec04c92cf10420e447e54791818a055c9fe473b808203542ed808d00a25604bb1844d0e764b22274c62309d11e261f2852b03851cfe2888f7283f754e465d8ee68127024ca73901481ab07ec06a85db27f659aa0fdc73f01aa02643c48f6d0116117402190132aa609845da92232a162744865836b0ab61acc384814103f61f3a3c4c73f0f122ed435f47898f1210c439f80d50bb602643c8808b08ba404c130953706d6488ca8581410ab61c2435981fb21361f3e04c87a10f82200c4119699083e00dc76447a180960264a14948b20d51e4602580991c8200dc9fd8ab70f5620849c047898e7e035404c95530bb64fec410947b1e510b760b782dc8e7f1cfc3c3c09922611e0e0b686f188d212942868d5481ab02648ac85e701aa026437891ab227d1bc62f380d50e7e02643c187870de2097cb6b80990f121584a3d8f47105605443d894211cf91e2604c944721111e1e04c80b71f951e0e04c8fdb21ee1584a3d8f471056052c0a887b1209642a4a1095391d5d1d06286880e8e7f1cfc3a085db013243a4a3d8743a7f620823a0c5e701aa1ce604c873925911cfe04c91588e77229c0a888ca8e73092c87446d9adb21b62171c4d305c6126401746d98b0a134c34185748d7b1d0c39b8540818f031c06284d28d771bd43c087248d63239448a82ab11ed1aa604780c5005d14762168a528257311431d40d581aa3f4409586bb08ba176c130860f0ab6554c06a90c70d6104ae35d845d0bb6022c06a86bd075204ac84893d52a6248a43838cbb172609f61f7820d841a1c92095c0d51f9e1aec35480d50d7a04ac13e8fb50a3a395213ec6bb01aa1af40958fb30ac209f4729412b88ba176c04583a92bee570c131814102ba5a8c28584bf025655d47da412b9f425a8c28584bf0db255d47db8fbd02563e2a36cd6a30bb640642798a030a9210445c686d9154d1af604c8fca8d77035476f451d8ac2088450c40d581aa1af435d80d10a391aee05b86ba8d7b147435e8f408db32aa42d38aa28d7b116ca6080432afd147604c915a81ab1b6406a845d282e106428e80bb2d465b54b088043011a4cac028947109ea0b8cb808a248a3b026406a8ad10d7a) (ReplayFast.packedGroup 6 0x1fb22b5c7f7010216cc21888a30c9615aa2d9d24f01021fdc32586e30b661dc629e85688b67192c14885270fce0fa460887710b651fde040825f07fa1834b6c8747248a03d23f9caf917dd1afe04c91548bbb4ac41a945978bba165a325c6bf0c96456209dc15b02751d7e6178c650ebe31a23f6c9f31d72279a3f3c51123a11f96966853d28551f8e3318651001e3dfa3c3c787225d1e8689f809922790a868ff87a1170a0a823d0caa7053e29ba325c64b0cca463235fc6690d7e19448cb4777a2aa02648af475d8126492c04783a88dc71d343a382f30cfe1b8a264c77709922bb43ae8af08eef2b7456c875b15ad0b760a382dc8d33114434c41438b32050a084c091021112d63b784b48ec3280c040475385fa1d4a289c4610a251d660438ab08eaf179c49d46338ca618ca083c087020d1d4e1838b868e8714843fb42ed92a60bb2395c3090e551cfe0eb807e8e771ac489d472b860a0a3412142a1854229a21b6c36d15351c6e2fd8155029a3bf2340c6810d1e1c9236bc3d326a517ee7aa814b20a916de0078f6285db25cc17645b3980a1d5c60345718ae24364288852b219116b6348925117d116a629187a4886310c42d4876f0eea2bca2d4caa90ece2aaa2b8d0d9110a4342294cb690bf650ac3bb8af4853b061409c429b94620a74522829b14dd033e29480ce8ad72bb4578875315dd15a664a8c930eb230ea2b3caa115ae1d8c56e44c98ee61d8457a429d854e0a7451940f1954e03c4577435386a613243ba876315e91326576875f15e110c65778aed0ed62a9a1b1c4311846305c1b18c1c896b1d543b68c4088632dd45af835d16b10d5e59f8b5516b60d5c5ab42cd94920b34523440787aa05621e8c03b258d0e2e55d8ab90ea62af21b2d2c91e9d0d661b283592b490d96539836515110db655b876315790d4e5538aa90eb62ab20a7c6d7029e16b42d48ae285db0844146863c85c71cec7b641499a9605241ab836914e507ee0fd913e857f0f541e8863c83f705540fd42bb8e7e3daa142c6b5092109f64a0893909662492124c7db25a5040e0798bdd06da306c1ac8c1e81eb312c6ec4095850a0252079c3d906a62f7204ad4a907920afa040c5b3012a020487340938e0a4d62040c093202603cc04a80811d3d03ce04985e70ada040c13e845d0bb6022c1d484c9097e188c20b803501ea025407995810f4221fc5c9838b0e3644f412482bb043a57ec334915485770b8c82442499fb23fec10e852707be19a498740f38126025407a81030bce15b413e80350576092401a912f01e6453a124cfd91fea158410e824914310aee7f291a301e644b213ec45d0bb6022c1d4862304c2560415d4103812a5c2c8a640f5812a020474f827d043a025404985e70ada15a4081913d08ba1064264808b0c4612fc04085db01ea560443f8b930e120bb40a983dd0a521fca13ec0950126179c2b68569020644f401a845d0832105c25f90490447053415a4103812a020474f85db012a024c22e84190bce15b42b487a1020644bc10e8223097e09f4176d417057109f62948153043a28642ad8b930e12137491988492b4e4532111c4bf08ba022c8a08a190a1e2f4c2ad88451726200c384804309ba050413e4103812a024c22e8419097e02046fa822302063adc0a987428207024c6fa822308ba106426784d10bce15b425f85db006a040cac0887f17261c2429495d28207024c6fa80950bce15b42b487a101020904218872b22fe158408142e3a276053417642dfa33e58f49ac42bb896a0aea13ec3ef04fa134c063871b09263a0215dc60f25425c52110c04302ba59ba081c035143254b411081032de242b2144c3d52a11024e04985b2845b51f48d9905681e7199c8d24093812602548734093812a02042b5809301e608b4bcc809522fa0aeca6c95cb209108b628784630ae103ce01c85e70ada02542ed82df051203cc11682bba88e0ae2079c28723760aeca5985270572539c0a887b90f6a3d1c9198845191203cc2b3428985be0a24143809527ca16dc022914d033602fa16fc03908c6143ca7f88e10572091cb6b4289807202541448ebf2966207a144c5db0072179c2b6809508c60a24760822d080d0a2601c87ec8127020404a80932f320a2215dd1bb2de64712144cee51c7e119caaf94bd1ead024e04080951e7200e4049800f048b5b0c7ec40f384be468a049c0f3048a025401c93bf0ac220ac4128f47262e211c0aa814b01261f9c82a9061057641a2122c09508c600e428787ed048a11e400788e1108e35647ec42459cd6229472c40f3812a09141448fd922fa447c0794289812a003c01c93bf0ac220947a3884702a21f9c15c82892bb63fcc6ff8ffa85133afc6ff8ec6848b0254122970b1d59091601c87ed001d03560a5903a810302548a5809521ce179c2b687e5012a020422e926b0832050425f926d01aa0a24122914f0a52446a144c03d016e525484a40d5a3520a24a38803f05be1174028808d0bb656043f180d5291a0b8a40dc8bb0171020601e881b0102207e53f82b8903700f404082b9103602543f48efc81031f9404a8f39010201449248271281a207c6e694130f6a211441e40818bb6020241ecbd32375207e05b912e90371f9440d881f007a14a46c987f6903f206c40f8529007a29f240fc095007a5b8c7b045718ae2)))) (q (q (ReplayFast.packedGroup 6 0x1776bc485d19f96455c01d851b229516ce98180968b575b448c545a3806e50b22b5c163023a221a193c56b064e163e04c912e8b0f02647a4456b864e44c22a2d1c1247a443a299c09926aa439a238c03b1589051628c8471098e05143ea93508a2f518c4614327801a0c9c12a851708c614cc2b5854517a62114411947d138e05d4741456b8a2e095423183270ad65d942e0456b8a66095428b832719aa2a0c847456781322a1c887453384aa145c193853317a62114411947d1d4d1516b4b8e5e8a6714cc12a8517064e00fc66a85c119aa271c0b68179023a57ac818453384aa145c231832701325aa47b2451f807a146e9e192a68a2f0c9c8ad44ad8d4240ca193c4ad064d041e0838900864f0c9c8a54511a4624c741b6432784aa00341938fcb08d2021c02581270bd612d6025808708d212d2193c511064e2b4cb3e8ac68a231b1487444b5a54e049c9fb8454895b09543309776889702648a8443181323ce21efd44f09590f6e31b8794872317445ae437582ea5caa1b6c4c10a1a1c4c26c4327894a3fc2177c63b057e4a1a15dc0991ec237b488542b182de4d42151d5d30bd620e213bc0010545095609791568433094c98c9616820f1f2408341a795ee4f2a0d0c4b512c230fa09dc13b22ae095429981a7043204ec03587510102150c13b8651034109de2998751232619a40d04255827601ac84e42199b3a069e09d915702763cf409d82550102069c10c425580d604ec0408f1721ae432401d84650ca2253a0d3c03b02a2069a10cc80f1ef104ee10c851f027601ac3a880810a8609dc89f83e104aa10443878c3f25623104397915c84ab367412a4277a026095610c813b288e3cea10dc03b2b990866035813b2135068680981a0831f20fc3a386ff075104ee035813b0cd21d442a2818e827701ac3a885430276063a0d0c41101fa30ea09dc06b0ea2150c0d080810ca204ec10c865104aa146c231821b0ea211e4422880304ee117413085170992405c300856684ef2e7c7ae4255814e5c2c80985a28437367478e413b8ca2086c7a98fe3216205d4809813b2259086e32887510436194428d8255056209dcaa98eef1eba05d409dc15302760b3a158c4630a3611e4422884310064814b4e8b9f1fd909de231851b1d76392473083e102a6117413084c1010e05d41c881c284ab09dc12a955315063bba13bc46308f2210c902969d20263bba12ad0131c91086e78e95532e163a1210cc0992305068603587510a86068428d858e834301ac04090a30076202a0c7c51b15ad04ee42e8be680d701ac8ab806b025f02648a6406b8342063c10c913f07be04ec09786530e5e01ac3a88081043637d415d853d0861086e329872f227e1444b0c88d510062f9ca0b81fa843304ec0c78218827704bc0d0818f00d604ec89f824f1b3104ee329872f0ea2020410d81850a2209dc94687470dfe04ea10dc5110f4a40ea10cd0911e750686035818f025e44c405b84c11d420c9c8a5418f825e01ac3a880810ca2068445192b1031e18542178c6518ce1dac61741a18ad604ba0c7c74d2c86063ca47412f890204bc28d86690ea2112a097c08122ba01ac0978081043206848968255282e3d4a0d0c1a1007a505c10d41a1816e118c28d81a104aa3aea10cc08121fa029c10c94170b4600dc10dcf5d0e1e2ca210cc0b708c6146c75481a188f221143da867325d904be04091390ea2020412f83fd0ac6590c163875106a624cc1b6406b86ea455c1ba812f00d616ac2d986530e5e0fa43a88081202644fc1ef82192c86068462442199826228c601406b86ea3f2c1ba85ab0b6643a479d82730ca611bc39782d125f6092ca09924300d61eec3d9821b04324b6c44a9205056218cc3188be507b61b1c2a6858702f60bba2d9c12f06ea44c22d5c375090302048ae4375a82e0dd2218cc95114630ea1bac12f010210c4240865108ca43ac1ba8fdd1dd2149c5664375a2660dd479e4481a326448c7bc8375201110c6240803d025e10c43288463129d120609784311e42194423196388863118c28d808108622a1c7f18eef0cd22b32218d0fd1e620b8e334979a825f2ed42188f3b086204bc3a88481222a0b8c6d7913f259a1c3c0aa8dca85c710c42409115239a0b8c40b448188620b8c89f803b0bb910c6097808109022ff421885ab2eca3caa2d5c56b1e622a1c777448181020b8c24091410b561944232803b0a4e1b2a2d5d6c5201115ae3289672890300ecb7144318ea2228c3a392b12c86190433f843125c60b12171c12f0ea236bc2b5412f85c63cec038812e85c704bc2cc808105c600f400784812d8638c2240d70b1e79095612a8d9885c70b8c3288465001e5dec71b42e3801e3cc213bc53d192904be3a8856b05c60f6413b80810fc6149c325875121da1204422884b108e1ed44118867126216cc37c8f251c6e3cc47958037279204bc397870f0b561de22d9d5972a4e2184123855b0c1a1c243bd815522821cbc88342e38ea215ac2d98277a27e0b8c13b8ea08bbb05543878b8a85c70b8c87682551ed916ce3a880810b661774218464b807a1b8c5fe847d108a208c9df864b1c891b8e01e9105001d16ce04087510dc6149c3f185b30ea259222d9c7510ee109de87482771f9515ae2b585b307fa020495887e48c97003cb858f748b670ff412f856b0102) (q (ReplayFast.packedGroup 6 0x4bc477e45d181322eb48a945c7898e4cca2e0c04327210eae94695e90e3e0eaa2c7c3cb09b5162e0a9814d2029159e23a832683c3119c0f04515a40a1452296c0991d3d149e3da87cd2eb6539a28ac175139618a4aca435f8e060d7a26dd3590e061d72250c0e51e5a55cc45f4111899a0442240c64d1e7d11fe93495ce837f0ae40de8287006653a40a887b70f7224c43ec8113168e56ac0df42bb894652cc23f8099012211d4040931526221ed4422883d17a60aea23fc09923f20614a598475010246f483292f9294911de04c9152878f13342c54341868249a21c8c16d2bd50d7e38283a8815b0144056839100ed0cfe3248e1904e6223c3fa925a86271c4c2b29231062620a421f97348627551491842e387860f1cb40427780a2023422e946f235249ac147935d266e082c066424f899a5332122c7c922e508ce04c824483c311947f1418b84e63d0a06ed40f16f60392035c06b225e02640359130815302647e440978e321842035c0a90102025c03580dd281a19a404c829114de3f24139915281bb062c054809700d65034040823329b203740f042339dce5e647dd40dd81ba3ca47af8213807a07eea558ec281bb03743d987b9240a48cc761905f0296131429184da83c33dc412788a68317505c05440ddaa4e504c19f40d584264c6c21f936908ed03062338ee481571b542af8ca0815302ac89b8a8d0182025c32e80ab01523ed401e85270e16253c21c95d2815302ac06080a9012e119c06a95f1048e1d4406e865d08ee211440181b910461c2c18940d5818202ac04b875101ba197489687270e1a324c29e8477108a208c91885f5070d02ae54680d50182025c33485670b8200f4055894e81ab14cc06040a98182035405496d08303129463941798aba32ca054c0c1012e197406a8a8d01523b84791852d08ce22e2054c0c1012e19743ab80a881ab03540608f4105c6025a06ac0c10862030404b866904a602a2060d13122b6025c060803f02c60274123870b0cbe4e0c87440c1a2b63cec04b870b012e197c129803b2b2e4bdcbc087b8812f030435f809681830304a0b817901aa03020bbc4012259030604b858f012e0264060808102f250340c081771dca09dc7b34181812e05e40608081281a5364b6280991ff23e4cad7956d10890306060858f012d030604b81790182060404c91c929b2503404c8f6920d23fec0a5846706bd060608e853902ca10040f0816d29b250340c080991eca41947fb814b08ce14840c58b8105522d9a0c0c11d0a72059420081e102da5364a0680991e72198404c825303f606047c941fb8132119c81c818b8296577c00288148303052c2908b808183025c04c817901823d948a2940d2c261ed442280992d563fda060c097013205e40c08f5529b2198404c8efd01821484a9285568303025c0bc94d90302198404c85fb01820d7a0c0c2510cc2055497a843b0f79035629c811d02c6079c20080d4812f025ca0b915f02f214e423f809701ab00fcbc84097a2623cec04b80d502f2062c0a58180831707ec29c8401281a08cc040818b04960cfa0c5c14b03150cfe0a5902a849f052c19f4097a2be05e404b853908fd025e0bc80d5281a44fc240824f1f96025c3d992051d86452a06ac0d52261110e38984c50885035606a8f3a83f753640fd447f88020dc20c0d4d920e503568af915b01aa06040bc433fa9b241c2119c18902b6078a0c0d40d03020cfc119814b08fd0cfe20085390466052ca6c9071067e417a119c539281a08ccbb784a08467094c04b840104664572250c15b052245741f48b508303503489f815504a6060404b40d581aa05e2248c03b15c903568ad8dff04a612442008df90e12128406a905f098a052c04b87d30f711286a068fca86e30474afa40d584a637fc06a83708923452c6ff81fb04a650347e583718e7a14e423685b3012e05b43d9837125fd0cfe13985d50c92012c76187c70f821cb40dc8a970f2d06060c0915c84671eec44a92b50f66021461887090f2e1cb47058ff117763e520c5d07120be01b47ca41818f6648143dd92b51c32400476191b482f30c9ca0b817882fb14542f54179864e02040c0817902fa3d2c7a98bfd1e9a145467e811d03163b8499b957b1e9208cc19f85dd0ba2022477c418b898214540c585f71df1062e54c816d27663d220bec181064e02040be8bfd03163de432a894f007a3caa0c5c181064e05f40bc808117fa179c2b6811d09224cdc28a818b0caa11dc421882d129e000401e93f31e4d062e0288d19031602e2248c51508f2210c41684911dde4a9c7b3417d83023cea0bcc181064e02040bc8f4b1e9e3d4c7a685152df22114411947b1e4505e6bc4818102fa0c9c0408bfd02f23de477482778caa09da0bcc327030205f40408bfd02f2124632a8515129e0004a058ede84ef09dc4a741799dde271c24881791e0d05f60c08327010218047b8417b89da05f40bd84a10b8d18067b6864f1e52158457092a3158d17ae19f84a50ba3130442b956b105e21a4211861f09d906062e88327007602040c089908bbb04740208a99063a061c0c18974892304740208a9902ae47b4062831d02da503cb1984911b2e195433389c7201917462ee85d10bd6383c708811d266e062c99545eb8bba1744028808d0082047499b9763265605b40c594f11bf9) (ReplayFast.packedGroup 6 0x33c054847500d6554c04081bf044e04ec0becf311ef200f428d8f668277033c23a806b0152554c09d8f4508ea033c03580a91b5e554c0538081294e0a5c79b817d007a11d4067806b047202a46d79553008204749708791003a4ff40a082b504461304780417d88ea033c03580a92aa6119c0438f2b02fa3c9a113c0cf015211d40359553010212047a141bf819e02a423a806b2aa602041138f31007a06fc7bf8daf07563d720dfc0cf015211d403595530102198c7c384090a720f5c0df8f5c87af00f406780a908ea01acaa980810757088c1d5422788ea033c054806b2aa6029c32882271e8a11d4067806b047202a404084090a72529c9c28297019e02a42f3856d008211ea113c64d08ea033c054859b00d5005600a822705710dfe01e841c844f033c054847500d6554c113824988ce3822113cf2716ca3caa10cd5531e4106fe446871f09862ffa00ac2b9037e00520e5c475015202047048f30837f11d4067806b015236bc0df4015819e11d4035842d002a11d405480cf00d606feaa9846706fd02a6054844a825f00fcaf940a9825e19840df8219015104be05480cf08ea2a3409780990eca3f620dfc0a90572033c23a806700d504be054846708e202a409780cf08ea01ac04c90a708ce14bc04c8b08825f02a406ac0a7057902a605480d50acd02a609780cf016e02a2097c0cf0862035405b8513025e06fc54182b8837f021c067803f2be6072c0df90e48397130412440d58a66072c06a8475001a089c04c8fd9138e51b43f0422781aa161a0e5c0d508ea10e406741bdaa2a048a0c4d31d045505e62ae855881ab033c22b81cb047216640bc82b9037a035406780b724622094423967f07ae445c7e340d589ba033c05b829909c601741a7871302a606242668bab018a0574a209463048e508c8cf935901aa2cd45cb86eb0c8e1974113962d0e61062606784750a1e3ee42f8846108f105e60678457007e0a640d595f302f200f40c49175132106260bc871304ae10ea0bcc0cf007e57cc8728189016e3ecc043846702f2408a0c4c03f031211dc08092948a1f4ba404c902889bb445c872444182a60c4a21dc3bf087610fc220824883971054a998475039511de01f95f324a5030604c80c088af026406780b701830304bb28f26802b033c020811d02ca11dc00a845681831184060447b823a32b49c94479811205e21bfc94f007a3c94a6c837e88ef0a6403780410681118e4548c70887301ac15c434187fa1d140b2811d032658ec00e858085d31e3c16342b3a04a2e9487c42a3854614f20f0c2992a5a090452240cf83c20d0415980cf1cf259fc422882324623a220f0c1e106820ba433080cf2f190ba61a081e10cc20acc233847b108a208c40180cf29b20ba42b94341819e10e2159c34108ea078414c82b3019f1744067834108ea0a6400680a888730d04753411f8172004408f434181320d0474f441f8102454a1d5d4d91e0d0dfe2fa8ef48683033c04c84750102454c01b84650ced0aee1fc969e83e30d040f842a384be0eac38f87f111190926290803d0aca0a8c4a74233a9d605b44e341ed880a5a7a0f0c0cf0a5906fe260850f0e265ddc1b694db0bd257220bcc521098a1c4c0a685f529b617a42ac4177a8ca206a067c177037e05e406781e10acd0276021815d2c22027422381a883c311d40068099006e07840f682bb1fb107b623a800d006e5a5c23387e91f1d078623a800d0f51033e0bc81bf02ee078423a80cf08ba404c8969611006e11d4040824908f22114411841f0ab6162c81a880308ea0204124845d098a113c26e85d327a507860bb81bf02f207841b58fc5206a4ba484a41e1a02644b401b96930b161d0a0bbc17702f208cc2b3417782f208cc01b81e12d2e11d421c846703da1484a8795d30cba1c24389913b02ee37e20f0c475001a00dc0f04233a82e06fa0f0c1e1132106fe23a8179037e00dc1bf8233001a5b0c770423382f200dc23a808104650dfe01b8a7f06fd06fe0df81790ace05e401b81bf08ea02044c8824988ca118c8c941bf88ea06fc0408179006e08cc23a81bf010205e401b899108ca5364453814b20a508ceb3a8f52837f05e401b8475001a08ca0dcc2832a35069e83d8561206105e60bc81bf013236748a84179837e17ac03981a708ea11dc15c81bd02f24b5c02b8045002200748fc816d01760a1c0dc80a1048609742d281990fde47c416283d91aae0c8c12445a5813200dc0d28b2b07aa0afc162863f0ba6085c2de80630d5e23ec3d685652ad6442a23bc4a3037105e696b8057002200748fc816d013252cc0cf81bd02f2453c05d828704860c348f882c51aae0c8c14a83d9037a0ae4124d5b501c6050412481c28373179c2d241a7837e445c0d381b908ee45dcb4690e5108a200c84088a121d506e60d381bf0bd6445c0dc80370bee4bc20dcc1b9208606e401b8743028e162c85d41b9a26a45dc81141a7837e445c03981bf0bd6069c6fa80370b82091c2fd965717a6159442290e503721c4cbd890f08bf745042fd907922ee40b22fdc0370447131411141a7a9aa0044b6d8283032249b40b18447023e5c6c0d345f782821d0a2f5c5d1015105e601b81788ba300dcb6142bb88ce00dca75816d29564a920dfc47500e617440408431057a0aec0df41798cb205e22eec141028e))) (q (ReplayFast.packedGroup 6 0x4262029d0ed00761074410882d2c16421a01cc0211e163c6401e841d104220b4b058f1280430d0404380a90042033c01c8053186a03ec0bd824b2826204406587b30f72156c9198ea309821434a2684d90ba61c2475384590c1505ee61a8e8881f710ac07d90eb0a7a439a029c0cf02f61134139803d00a6146c79c4053af6a10ac30b8d071a123dec32988c118a23024396804100a60bcc1e2925d0ebd05ee2398f2b0982143461a8e372f6a352451c8f26807302a40108f350a3e00e42b99132819f064c067842708860e22067c193019e5e649678821240a2f940b68a990759033e1b8803d07221304286851b1ec600f42398087043e193c2b081f7084220e406781cb1042175c2ec86c70afe1894427817b09e10e461c88f7486e33cac28684c11e4e3fbc9d98041023a0dc20c9c19300764b3c410882d0abe15ce28d912e8abf463cb05917c8a3f00ec1a4d0f90a3643d20c9cf4d1e4600f428d8f4880430d0401081930692113461a97991d11121e43f8a92889b30d471b803d22f2107496c921e869309cc29b842b090e0a04535419380420d04054807303260d24a6c95cb20690d2623980871c76011ca3e8821240a20b4a6c8ef9098a20047a492c50c4e02ba0c9c5370856121c9848041023a014c0c98b7f07920792010c0a906820d240104443941a48f475244278482109c5068e45043e193c2b08bb925462f12213d0ed173638da1a4c34929b25e641d6d0ed2442572c814434984e60d241648573009620449dc8f7c869343b4793834905923cba010c0a900420d021c3c8a702960e1a010c4270592110c01c8473075a465496780210baa09642ff4443a1da00ec20e8821105a582c87a44279e9e3c8c1bf8821105a582c7a4438987123a2207dd4130f66481407d921e871300cc2fa40a9868202a41c482bd084e185400784270072021c2b08861104220ac98b84ef08b24534260850d289a574c2e987090c22097c89e442788b2021c01d841d1042209c91990eb09821434a26939f09b2174c0aa87090c22097c872438985920af2055c70b0156157cb248ca2831b1e644b4879a81530a6403983411e4202a40c682c91e7a0e249d28f388713147c71f418d8592518408e842707221304286818d07121cbc79c84732c1612947b74389a3423da20c6c50d098214ec20481e7028255d2054cf210886021c054859b031a3d947b085d51885063601a818d0453146c7bb418d810e17541c48f3c815311cc04394d90a6e02a422690b9031a3d9477e85d50451063698484470b0e20bc2b695a304e2127c281818d032647c480d4587904651f42c3456d8f8220bc63742298aca08a2226cf631c8a3df459c8f02815314dc2cc841508665eac054954f0a46315a221cf2108e6021ca308443084e0e4426091a11eca17542af883888870474a308f2108e6021ca6c85371aea15b48d08f7d1e063d6459785d5088502a67c280a91ed1109e2db851f1ee90e468d08f6086e30e4477a4341844608cc04c834100d61e1ca0987b3240a4e3c10c43418466026414c8073001e0af421395db0b320d0422683850ac22b0a1a0c617043205941fe804106820a8c1b84427884e1e8230ac04b2772003a2f8d23d21290eb61d685f08c0301ac10c45fba5265a3c07345f780ce130a2fad52d0f7d0eb612c83ac8be346848c045eb88b20202159c2b321e917a612b83ad8c8600f41d644e589ca3ce207bc0f70249174607a8103229116960ba816f1e01166e7238e3f0d8a390a2c3d2311c8d16069538f3c8ae73d2479388111ec915b67b18f271eca3d5401e825721c5159e3c38a0d046506fe0df85028a7b5ea47614015802a5baa1f4c01507d1043600a810c8a6700547b8452f802a433a296c0151af9148600a8d808a2b00547204513802a3872287c0150ce1140600a866e89bb005476644c3802a456a256c015239d120600a91dc88fb0054866447b802a461a23cc01521a111de00a903a88eb00548374471802a40aa233c0151cd9119600a904a88c300547654457802a432a225c015229510ee00a8fca887300548ae4431802a4422214c0151ebd107e00a917a87af00546fe43ab802a46e219cc0151cf90ae600a8eae856b005488a4297802a4472149c0151d21092600a9088846700548744227802a400a111c0152135086600a8ea08397087c2b08b00837f0a4c280413b8c9e0adc84040cf8ac2087c44140a99c9620d479940999e76005604c813b002a1194b54401588ea02a404080cf002a02dc035843104ee06fc32a9742837f02a4067803f27e202dc8968475010209dc22e926b0282584423a80cf00d60ae489782b3007a51ac8994015813200547e4413b88ea107c05440fb808a4b02060c16d067100562338015013211d405480812eca444200ac1bf018204ec32a801501f62a1c87c41bf802a511c27184672eca030409d8655002a119c791955f138e384c10c40c182761934053800f019e02a4aa980a7018104ee2339765002a04ec0df8475015202045419122837f06fc09d846703965d9409d801508ea02a40408233095904ee09d81bf88ce06fc00a413b8492119c290847d1086481409d8675243d04ee00a84670a4211f442185150276005479186a1138e0866812816d0c3504ee12480150276119c0dfc03b085104ee067821901510056b6280150572) (q (ReplayFast.packedGroup 6 0x2be03083eb1d350186a23827300c2029c06880af020e103c23a4107a22e00fc062815d013a1334a31813d26b219fc9288e7706f902be29280d1222e1e846a3885f10a2216c416815306261c4c20785590ab654cc06885250472041c2e4857b015d041e88b80d1007e1b4425e810b00ee00742389631068d0186a2380211e86511c039809904e60b8410981071efa103c7828d150a4a08847c28f652c960ce48a2815300c20f84387886310b61564433882d241a1df219cc4cd018a023c020815f2a8e109ca319515082a2c140cb8dfb191e44940b3968885c30b841398107067208ac19fc8211e7220b42c04339814e3dd459e85b685c309cc08382211e7e0b840a08427082a49547a242e18456209c91994691e8909ce1f5827304890ace1f5821884e7034410c424587d638e20fdc73d0a6a07ea110c73d0a6a40645bf8447089208449d48639020a18ba109cf77167a3d92055c657015507ee3618a7108a220dc122850483971c4c3858248827700847a14139960e053a083c42b04721734222942e816310944198859097502be962844a80db057c136403988720086010803900da02bc0588107213204ecb64909e816302bc058806d0072008408395c3028205740b49015212e13141cb90a0820f00e40e580211cf102be01c80ae816301b401c80211e1a00e401080a880db008409c8039844201b40fd9013007200842398617014e149414882b305c209cc1db83392b86050408380b1205a084c83043398a4a0b841db822103963992170c2210072103c81a42b3807214941108787076e11da110c06d03f600e40108617014e0a4404983e90a4a0aca049c22102ba404c22e95c3077a03140ae804303520374ad9879d01250ace0ae901308ba1e840a98b4f077a14fa0fdd447086e3c8401e81fb1e7102c60ba939f28b202c2083c33914da14d407e406d856601b429283b705c2041c01c833f08ea570cafb816904cd0cfe0ae95c309850ce65368a690a6a1042159c10703963a9a083c2e100da17540e5802108e614940d6810710220cfc30b82330566570c0ae8169206d0ace22d80430116330c6638e631d261674746815d018a0d0c26684a105660ea2083c4c1020d0b8601c833900db00e421b806d03963acc03fc5ab2b86103c0ae905080db10dc03f806d00720b84afb95c3048e05a489685251a8e218c95a922709f244ea170c43700da116c02185d5007200946dd81cb004211cc30b8ccf0a4a06b4733815d29d6031426684a107524944159c2e10bc901b61598141039600e422695c31d6213040368e8a889b175401c8473010e029c23d8175098221043e483e901610ace04384730072175422681cb089e570c0ae8169225a00e418982b2889f534c758444da9a611ea21bc039288e3cd21dfc42b09090ef680983c68223031408843b782de5cf4a2c8be48673029c1398617044b0a44034822484af190c57341cb80420fac61a813980724252049c15d018a04e4049972c80ff1e1c01cc07f288e00e204bc25f012d00e603f80a7012200e203fc07f07d6072c06880ae82c73ce459e840f1e0102be010822280ff058c068825702c638e414c80730c2e10ac11c804100fe4b9403d810b285e01542a886d12d92029c01c8525015e00f492f841c815f3c9c59e840f1e563bd405782e327150a4e78085351e110926994914882c7008404c81630432554c88b87a102a608cc18984c282c7092419c955308fa445c2ea87a10e26058a12bc25701a23cfc790947b104220b4b058f3884af008412b82930a2a0ce423084370ac2103c20d846710520dac0ae92b509ba10545b88ca509aa01b212bc0210132554c88b87a104ae14940a984c32a660eda12bc24908fa17a422b41cb80423c320d6c3bd2e7902be0af97a528c5014e22787c12989008605381ab00a60244010405380a6095c04c81ad008e02bc0e5938f0f8624c441882552d06415c21842578c02014c0d68bb50131014e0d580a72676014a0d6c1ad2676095a15ac0372a85095e12b84c3015e021c2ea825509825134036882128fa0a4a12bc06b035a04bc3d080af010e130c2ea871302c60ad42868a0682c71594918825724c902be0d6933b015e0a642b38163043102be05781ad03972ed43c340af835a4cec0b18473077e09cc61a84dd0baa536423384c5089e072c3e08821015e000420e43bf898606b423980870baa1134a3e8821100213141df804329b257cc23243bf835a11cc04385d5089a51f44108801098a1e8438994d90b8211c412383be889b06b40b182b9089a445c3d0444d82c653642338293029a0c4a1cbce190e2621ca0d6c1ab014e00e20b1c0a7035600e499d80a7035600e401f861700d657ccaa9811d02c615ac0d6842c85df090c17740ad872e02b20f0c05d03c109deaa98276835305740d4431384ae0c4a1b3c36716750c9e0408326888711a4a4e4427a49a17ea210c29918b110662288c36882f17ac2f643c585ea1d4a1d6c5eb2a150e463fd8080871354a404043718bd610621a0c5eb082d0adeb51808083ef4824040412788d2049a0e5c4730eb1064e32782b682f7052c1e840fb87de1c8a036c473010e37a201cc021007201b402940cf90564c5c0ea909480db01c484a88cb00da4262054c8cb2591014e0108f0c8073008401c8053015217c484f40a98c2a) (ReplayFast.packedGroup 6 0x35c0b180ed036a1a945c684e308b213ec27b840d2a3201bc00d816f1039006e012819707ca23dc00d841280df176cac0829904be01bc1d68b071ad103b602982b70126014c06b81630082369c0d18761010211642ed81bd03be0e2430583990e12084c0b780ed121a24bc4a3894b0b4e2a52076c08108b2176c053840d29524ae40b785db01da05e41ff8f4884274abc285840d075203b425f821b1df9077e02980d702c601046d381a3037a020422c85db171a1a9420680232a2a104c95741bd810211642ed84f509f60ea494294a88347176c040958108b2097c15b8389171a1a9427d84f7081a54640118b072a2a44941604197a88e0a4a082c2650759035e02980a70126068c06b91b102d601840408459189e176c04084590082065c0b7892f075216149e6873709a6031c2498f2d01d60414a51860a836b020422c85db07120e8c30541a98bb61c1a0cbd447053d035e029806100a6020422c85db0e3e182c2ad80d683171acc2a7857482eb020422c85db0c1616fc0fb40278d024f3427d84f7081a4abc013827c82c731840404111887a0ea2082c5db0b0a4f343c082b681af024cb348162812b176c2e185b5012a58a204ec08108b2176c383860a8127035c04e80530042029c049843881af511c04e813a8163176c0408459011e0ea42688341018a057416f80b08183156c1c4409d80a602040538093013902c6b9682bf036902760298341288e1392041c08108b2176c1bb80618a820ada029c02100c2027406b81050162020c02980c122de149401081bd07d639d2060c061013a035c08280b10106014c01095c302821494060907f0476471a060c525037a062a029c02120ba45140b782e10a4a116c0458021234e11b402582dd167a014cb2991410492174c56e8a2909fa0ea2041c0d70162116c082815d0222035c058804302ba020c0cb806102ea0f7404e8021014e14940d484bf03be3b5c06091e283bf00841ba85911da2184c4324175820a02740ba41978162035c0ae95c282eb00848a340c1822614640ba969d0f8a0712058c105013a018401080b10182065c0ef907f0a4a05bc29387d70561077e0308021013a041405880c1032e1c4c3464197848a4172060c0211f063c1c7ae8525037902c6082809d00c202c401094471f063d74292871304a2054c270815307ba218c43288130fb60dec06095ee820b035c49e81048317008482141058a4a0084030809d020a035c083818b114e00847c18f071ece05bc59e8a2905c23de429a8f86831702740828021020e01840b6813b0f4a41fc83382530b65041e0a381511e0d041606b815f264a057c04e80610532029c1348069044a282c0a8818a81630274a23802101623de206bc021087202760308299014e041c0cb809d01ae036414c84110a6a1cf426682e327524d242058323065e1e4c142829906fa108413787f281af0184083819703be0274082823908b60f1c04586230e4e116c2a4811300ba49ac4fc80d72b6638d40a4914504264522082c1052031077e04e8197020e018414c80a70566116c1e381df01b3104406c861d0e7a14d49a141df85660ce404e8197020e138c03081df0a921c9c555852515422a9c1a1865f0bf90d0e0e58ed883bf116c045853503bd0ce6083819700c20a6413395f6856702740cb810700c20a6419c844708920d0c159841101b21cf429a93a9091a18e499f84330b724e1a159c1050a920acc14c84830c550d0e19c8449088e02740cb810700c20a6402082390822036439e853527524c7c4b9863902024b2c46e934901d108e60308197020e027419c8239020b111c39e853527522dfc70b810526f50ce604e8197020e018414c83392032104219cc09d032e041c03090190473152411c42ef853210849a64239853208e2159c525154105160b591b1142102761f5809d22a22cf48b1409d832e041c03080a705660bbc04e8e651d463a740b7814485df570c0ae82ef081e40f2177c375167a44f2159c19700c2511c79e83751e6d065e0cb893d020d091629287a4832f511c1229447032e103c77b41978082041c0308299014e023c062815f269e545419c842b068613344d89463032e1cac85a8019061a0bbc2c697390bc20aca1a1c1070672029c215815f00825e9428b95468673018414c8069082a09a45828a5a85c3051c6e9885d0f110ace4cd85ca853f3c0459e8efc847705bc26282b108da1f52083c2b3020e103c23b41bd8aae217415841799456288c1558a26820f0184053829f047605749a794eb032e1334a319441018a023c0208299013e1cd422481bd020e14942a39307216a28fc0bc85490ddd05e60209515070200640bc4107899a1cf498f8211020d06f6216815d0082027c224873528c603140478bb7285e06f4133423b853e01840538299011e117c31182e102be1e84210826b07ba147452882e309ce102cb4082f504764adc14d42e188be0a6426680c5011e01049a789b128c60ed40cb951504d201a428e872b003242d414d429f80c20a64193427381d63cb4b27423984d6108452842138cbe2a9a0bcca6d053e2a82083d2b72cb204fa058cb3d1ecd01fe2d2807f022600dc2d1910108da3d82057c4a5016101fe7218e3f1c66131ca3b4061a88e018479a80af00fe103c29287872b8620340a0816902ba44b4827871302f1))))) (q (q (q (ReplayFast.packedGroup 6 0x35414b853917c210c2060c0170086006caf9808329b2009c2328037083a13144108827105a48cc06a913b0a7229c420f40ab8e2611dc049c4c5029a5e1a013c01b004e0a6430040278036005c0138083222e1e84a6c807f846601fc1894083802e020c19391170f4251f4413923306da0952041c0170432006c035812f0f4209543898511096a10c203fc14d08ed01c6393916a80a71a0cb48402780d60ae200bc01b002e011c013807100a601fc013958b00a501feb5387ad29b2415cae5903080a7014c00d80710a6e029c01382bd00fe46040fd808280ff029c15e801b1f5e0e1a038c017004e01c4ac580ab12da4b22038c0a7057a00dc03f8faf21ea4e9487c402780a6006c0138537002e42e4a3e8821104620b479c844908da1ccc2b64027802e0cfca3e4017802e3a9c01380172f59016e22a89ca804f38e400bc0530036024c01d802700b65ed42158c4f06b65e9424684490502142c31e87ff002e02ac3d28e5720c9005e00d835b00e6005c03f405b8036029c15e80710a8a02ac29b805b2f3243b489488a70a461b540a0842715b102ae01d92c90496146c89040718076006c03f853700b6020a013c0530036024c013835b085601c4ac5801b00ce00ec5598565069101c60298093004e006c6278449050218ec2c4842b091a15dc0f786b90e7e267a013d5330036019c01d88611042209c415882d24664c5caea80270a6e016c89d80ab08da012c212849f2a9203040388a75209d01c6430882b262e00ec12c95d50036019c038913a818329d481240ab807654cc430882b262e575400d806721ea45fc12c80718e1601c2013c01b007654cc430882b262e57540398821105a1054486806701564a9c6f590f9004e1ca40a5811d00824134af5831d018a061c1728214815700ec430882b262e575400d8067225d024e00d805301263cbc01e8f6501560d6c11440ab8126006c0298f651e5e02ac7a8803d1efa2c1410f841d0a3620a47bb87a300b63e14b2586650b6102ae688801b00a6005c7be947b104220b47b292a7258a3ddc2bd90b908920302049c01b00a602ac049853700b60d6c06740d58e161fe2060c0c12171033e582841b104220b420a82991e722cc4134846d009610945fd84af17e25a3c60040938156014c049842b05322cc475a40c1850218ea055c01b00a603041ad801b00a6030402d8b05082a106c410882d21721124140863b0af64b147938f6301563da2060c053003601cc0608017012503067918f490d8a3d32049cb05067e106a041c03b0036460489d846d0096107429188210f4a20b4464905080ff460428d919080e3195c248405baf6a088200bc42b002d014e04c80530986562c3c34053813217dc00dc01b0125009e93d82752259006e029805b004e006c0388e79212a011c1169080804f009c00d880d213d016e01380530b32016c219955c80b7009c029845b0116006cae1814100b6176c15b83a90a1612fcaa1803d2101016e01380532bee091cae181410b32006c038805b21424264115855d00962a7c414909d256a08849d190a480e3009c068805380e2006c02980cf259d01c6053805300e2014c03f80830036029c0609081259e20ac98b802708b2176c00d95db09de39ec1bb825f01aa1c241d6408380fe009cb51850b2d9211642ed801b01ae00ec3d29015011e0d041d48083097e550c0aa90b30a36450206bc50b004e11642ed801b1e323c2c1bf8f13007a208428d9205105a3c5c9628221068215ec3b08f1f202a18ec31c89990daa131413886bd081a0d34aa195930252262a06ac03b1d0e148c59487a51cfe0d0480a40c1801e3c62049c01b0042428a03fc0d500a501be12380c080b7006c84a405380363c32013c2230037006c0498021081e410a00dc053056e016c02980810a6a006c22c85db0126029c013808b0086404c06883a90c4624142068c6b01b203f40378b93275e2a72037c5db2b0221fc5c6402780a602042ed805b014e024c00d806f0712116430580d700fe13cc31c82110996114c0fb84330b12009a03fc08108b2176c03f83a880df014c02d85db00de03b42798639025716d40fb40ed80a603b4304808108b2176c1d4806f0b32179c01081f70b8616d42df88e50c72244448a8919103a23a4153831f0ffa1b1c0ff850102e623ccaf3889e81db014c04084590bb60ea4029806f02ea176c0fb85c30b6a239431c8911122a246440e891d063e1ff436381ff02e6125c0f988f2804f009c02d8053010214d404980ec804f1c8412f802681db4ebc0b591b1142901fe04085350bb6560403f9251275e097c1cc81bd255d035e0da816a80ff004c6cd8023255a03ac25095b3072a4aba02dc053056e014c03f801b0126029c0128541010211642ed808b0752034402181f701ae16d42c6945517261c5c3c080c7295200bc146830300b5035e31c863b02561af4107820b018e00ba03fc0930036511c03f406f8036014c21981f68037014c04084590bb6024c00d808b202620341d482b7004a13e42798b8d279a1a045c94025810211642ed808b0752161436c8541279a1e045c9401b80a6009400d4027810211642ed840d09d2377ca544025ad92020200dc053056e014c04980d702c6006c0b591b10ec2020422c85db004e182c5c692a3126e103200dc053056e014c2ed80810126) (ReplayFast.packedGroup 6 0x4c72c421b802632f210ac0131f65084e0098d268423004c727420f80263e8a106c0131c6108260098ede83ff004c7e941fb80263ec20f9c013044d07c60098fe483df004c7d241e380263f120efc0131f9d071e0098fa08377004c7e441b580263fca0d1c0131fb9065e0098faa82fb004c7e64175802640120b9c0131cb905be0098fd882c7004c7d3413b8026394a097c0131f5904ae0098f9e8253004c7dc411780263f42088c0131f79042e0098d22820b004c69040ed80263492072c0131971019e009806681af2afc56484b313f5033e009843a80b753a43dc87d900b502ce00e801101c502c605d82872a06355c9a9931f0aaa0b14a2282370b2502b6009808100cd029e05396a281574cac02895c3007e07244968076814f11749358051265646a40e6946504ee584440d409d81f60fbc982409789961bf41d44093a4ce024a04ac4c528b6374a049c55d1949023e94e8788810f13041bc406b9a8e4bac70c4067807210ea023c18504fe234c0ab83fd03e2077201cc039008e367405b91170f4201ac6fa969302ba019c217853f0a4a2dba03fc44b00ca10e2035d1170f4201fc26140478072011c035944700cd0216042962728f901ae29980650851019e104852e80b714949b7404780b6011c0b283fd00ce0614a6c82a303c5019e023816507fa026423b87a50a161434a68825480b717dc04c40478f42234c05b821928fa20ac98b809908ee275411940398072003402382232026511c04c4047801a1e1c3d0822307ba1494023805b0082026422e8a0504ee49ac29f80ad1541016e11187a10432012e0e3935b28f9011e3c388fd0f4100e60068039282e026201cc06b04661e1c10c93db089500c61f283dd0e2900964068025056d009eaab81d48047052c3944021a026010c058401b90ca1f6c1674017883a4c74a3440138062008c02380130042005c85e90f0802f00840099139004600c4019947d10561ec49e48217104248149648247114e0554013801700360b246bc91412d4a0b02011c0230026009c00d933b0042392401d801705923b4428d8ec4804700c401c80270036005c0098021004614dca6c83bf114e052c829907d247a40ca011c03b00964b3c410882b105a4c5ca0980228097004c01091230a364442018c0270036005c22c90b9006100e6013801b002e0b24018801b004e005c1648013004200ec9678821104e20ac9029233262e00e4236804b0a36448c277914107fa158c05987448073005c00d8027059211640098021237e444425389cb00b6469c2e987092c5500c6013801b2676004c010817c802f005c00d801300424cec21c4027802600e2011c0130042460c9539192802f008c009801b004200ec01391c70a36005c45340278046562c00d80670076004c0108087230611b4967851b1042209c8c9923329b2414c0a584c507a217bc26f4023802604ea00bc14b0d39004e00b801b00264cec04040138026005c00d82b7010211642ed85370a76299406081f68027005c0408459003642e400b82b7013a1c2400b8081003614ec0138031011e004c0118459189e07dc04a816503ae076461980e907421bd45a085b50712091c9648092812b005c0fb809d0102006c29d8031004e02541c485b50156033a04ac017004e00c4040801b0a7602740fb80950026369c22c8c4f0bb65604053809724a24ebc176834f01560e7c2c685bd10e249a41d788ef122a246447294ef11ed025e1238709011e004c011801b01d6039435b8117073e042c35d893701263f5cbaf4095810211642ed80cf04be025c04a8388819f004c0118c3304e502760138017010211642ed860b075a006c29d80310026008c6278599014e07dc2da8b4113321d2c928809d028205940ec826524ae003c7258f7b115a3da204ec08108b2176c30581f70b6a2d041d680eb1e5a039408b94a304be0272018c017056e005c0408459019e0fbc2ed83a9003614ec018815702ca0832018c01b002e033c040853b08b2176c1d480d9004e10642c681f70b7a16d41c480d704ca006c00b80cf010214ec22c85db07520364013841903ee16d41c483ef018e142c38484bf073e03ac01895d281af020422c83ef0bb6560414c825f1d7a01cc485929924d204440ab80e6819f005c04096a3004e005c04084590bb6182c1d4801b0a7604ac20c4027802e020422c801b2172005c15b8017010211642ed801b0a76033c0ab816503ae076406b83890c16091c4858c330222008c00980e9004e25ec0a786b106c9024e1a991491c96024c7844027802e009c00d40d78036033c0b28017010214ec01396d925420412067c0170102006c29d84590bb6035c4b981db004e033c1c4860b0f3e0e6461980e6819f176cb6c92a312a618e42a780ce81b31ad45bd40d7802e020422c85db014e006c06b860b004e14ec06c81dd057e0a240dd94a881b3005c0fb8b330035035e040853b0351033e43c80e6804f020429d80268183020422c85db0b7216fc5a089990dce182a04ec5b50b8610644cc83a92a12495c39d40278bb60274383838904be009a055c5db0c722664b6740278d024f345c49508802f006c00b933b004e130a041c5652eea10fcae94027804e005c99d801a804f03043d0801b0106009ca6c80aa81830304013801b010653643ef947d08e2208441384c52466)) (q (ReplayFast.packedGroup 6 0x4402b96bd023e0062140c03b08b2122c28584c12ba64b3caa1870910420504baf882d030a54ec00e8045053a04dc9f9845109a2133c16a8cd7131109fe1a094ae84ef136c0cc83cb26a50536744821902ee1174b08803d006a39940a684c5282e525473c4275914e3c3a139d2c91196083a013d3ad004d095e010820904730644a238162846b052c11c4191a9b208d40c882388493094c0bd4235832208d499d820902964cec4538208846b033c0c8c273291a14dc11a8249032242e42238b7f0a064dec0b0423584ae01cc14c82fb046909ce1248066846b09240c88af70469096612c8c3d06422bfa12cc31906362c4a12bc1910a725234b6d82570d460f4c9a042578a7206442838af708fd040e195897502050926a59824904ae111c85c4257a9aa0164008801d03225c6c12b82590a6e547428188b703ca5e14074425986e252cc006425786e252cc59285370019092e355872284930204006424587860e0c26d423b8a1a550a117d47d0eca20ac89d9317253508b6228953b030a00749a9813f0796524a113c08d08a218d404b8508842354749bb80bb041b0fec0b29269041a14ec0f3420d87f6059493482e513da039c05992512492402cb2041fb860e015c33641f58afa095a0f9c583079e2e0a0cfc19f2e2107be22c89051311074e65b8cb5000e107401e8e368353008410641a588b6066c2c194c70b1e4d4a0cec4cd03361b4a0bbc45b2982010c068957e82d3001c96741618e92067c36b415d882e06a41c441319eb238f48a28f5d1b523d5205fc04328ba1e1a053d465016a206c3368131041600ba045c3d302b100d622e808b004a177c1f78b93004a177c22e808b0042029c3d083a90dfe13441f7817f2db2482498686110b7e16d41308639017e00d42a080590f2a2de402f40bf8042009405387a12db248242df930d0bbe117404583a90dfe0fbc5d0914901ea07640e99396814f117438c85df04c61842051d63f069a0f3405f403582ee4922012c0a3202600d401280a701a244b209dc85110d5029e2ed8299014e3a7409d9142814f176c05380208277451c32781e081471174b088035004a4c34b6490130bb6117405184e327aa13e41248d9d02ba1314980813a82bb44b4208905d202a194c33540a3806a4c3428596c9202611749358141014502ae73d93a52165028e8a080ab098255d201ac0250bb6019a012c0ad08ba022c01286830d2a241401a930d014605742ba8b930d764f320aec02101761174244808b075224140ae890b083255f4305415dad921174a98926b08ba022c1d484bf028204ee84b94971d3902ae74693a521fd028e22e802101160ea401289050d06133c01a8d9d09124c3424c8493015610cc051801100b2558409d953100be0bccad9927f01d104ee48591490e8e4b7430585bf01e9028e3419407249202e4336874f28ca0bd440d8ba103a6242c8a486e501e9017e3368057034a0c5201ad09104c6117498686110e3e1502012c45d01160ea4012803500be05740518b9302c2008498680ab02761504392868109ea1aac9a98af717a20a3cac285c88147009422e808b075200d4051815d24124c3430485bf02d2452409d84110a82103407a416988ba058627c961109a5028e0ae845d011600841d480a323fa2a4c30880112542501c92480b909f254c4a32833c82bb4c34904845d04c22a4c30885c305d24a8202fc45d01160ea4012805f0157008499095c32aa601448d480ab04ee04d40bb413b804211746fa90b909a5017e219845d01165e941d44035804257849f881610022134c05c84f52619009622e808b00420ea41c882b7004a4244af093f102c2004426981bd0171009601081f7056e0e4422e808b07520dac26984e327aa40640de840d0492104405c86392e4e16e41a940218276017c01a815d02d2404c068933b004245040d18197004a012c0b94169806a05749ea81c70276117404585db075212fc0b48153293608520b4d013044d04ee01a81fe80bf00d40ae813b20264cec12281fb02a6017c12c95c304962e9413a413b8276143401a815d2676138c0108025042200dc80981ef0b1616ba09dc16900be06ac271803502ba0084012813a82d306ac809802104e5057604081f280bf1304a4b4035819e034406786ad019e4cec067803503c6017c21582150376064c0ef405faaba033a026c007083900d610a8263044e078c01a821d027500d601a81c7027606ec123846b24361eac026882d1ba100d630b829104c628cc5078a6907ba071a005c0cf02d208540ce824d02ba00d410e85652422222449887dd03ea002c02f415d82ba04ea0cec0d103c505a699d81c682bb033cae18141267605a40ae80d1033a07bc80a820f03e313141cb419d8a4a17540ce948500c6218c23592b503e238640b7419d845a01ac11d406381121314a3f404f845e033a026c049006e0f743d78062801308ac0ce93311041001e25284690a1a13044108827105a213c42c923327e6108c22184ed096e12e426c80070012013402783c10dda1a7c190968b1076201c2a6867a84fb094c0f1427b86123632009c0132bf1046e009811a84eb004c2fc4273802612aa070c01301c109660098e6084a3004c13d424b80263fe2122c0131fd908ee0098f908473004c7c6422d80263e3a114c0131fbd089e0098fc6844b) (q (ReplayFast.packedGroup 6 0x40679e8037274a00647aa81531e2503de005801f017206541e280b52a760084b51826103da150205ac29900e5007e14c801f00e602d200fd6a324120be433e8101020a49fc007800b003e0be405b801101ee00741c280e8820b008408285c317fe1502082c25f2b8a1502080c00b0d0e007490481852926040412f8d790b8653ca080c8d3001502d60058057003a5a8c22c83c5061a47c416d8277016a2e840c28403027e04dc22884cf09a2075c43f860b25321c943558336816b002c22c8057078a0c348f882db04ee007401096a3016e00142a08405058a02d409f813708a212fc26784d1028221fc30587092f0d0156010805481db002c14382c4819f42fc00540c98eca437a05ec76521850236010804f00a9021650089f9055627d2037c1a500150156a57800a809f002c01084cd03360d0402a806f08b6013caa39516809f002c02a806f08b6013c0ce834100420644af6841104d61f42037c00b00aa021414584cd033605cc1138101027e551c26d404f8016021414584cd0336013c0378101027e57b49ac8691291a4cfa037c00f00160244042805506820084266819b0322443428483f50906160c97889eb00de294a027c00b0be6002c266819b0202551c00580850336133409f8db5009e0a2c02a819d0042064426d9359233e104422d925106963c7a042c00b03364d4a03ed5ed001501be85083931e190156005802106820032027c38f27b9008600580210072066c8fc40218016013402b801d099a066c985849b033e069402a91f1009e00849a3920904d90156005819b26a60a1c266804d003a04fc02b9727265e0f3cbc7800b009a015c0cd9353050e015499f86952e4e4824341856f003a36d4266813f033e4d641c1838f2bfa069405b80050e921b845b180f51f0208bc8f34055801613340cd910d0a1214d40b0404f801613340cd930b009a016402b849b033e0c340108d8b23e20b1c1978550809b01f40054021801602dc266819b2616126c0c8801d00ae04fc217819f23e24d1c026848304ed003e046800b8016015406796c9009d002e02a8599009e0084104800f000a002c04281bb009e0084104803300de1eb441780bd2d06083c0c881a2810b06ec0278021041200cc9ed806f0f5a20bc05e9683025501be027802104121ed4411959700de218202ac085032206ec027802104124b24453824702aa0154002800b274a05748a04055809e00841048085035605f40ef92c90322010402a811d23da032454c831d070a4a8c0768187030658cc082813928a1021602780210412511c042410b8ba634a2070c469094a20b442783f6809f045c070804f000a033c08582092676071c920882b0f62033c068937103c5013e08b810b0412033cae1814108b6013c07080e50222072c2454111819e1574989855881c3045c067810b04124cec068821501c2083c088812e81c30854067810b041203440708229101a48c4002882b02261ec4acc816e81c308540858209019e093409484410fbe0384ae180048253042c10480cf022320343ef800482170af4085410582ca047402080c515320c74b5e9515030625d49c940ed8252044410980ed02d10216042810482174b2413e8116820b0414085816302d2065a0c4c0f524ae056202ac17d00aa2014101820b2592091c97082c104e505f611a88a682eb2c0c45340858322071a005c00b0412511c0428174825704440c8812a82eb071c0c8817c810b07fc0ba800b0412001423784c10baa02120bac067000a07fc0058209022e05d422c846f098200cc286947d010a574c41585d30e124c5c533417582fa045c0c48175001608240c885990352003c13941a9a87e00120c4c00b041208e40be4175801608240ff8005031206d40d48174836b06440d4943f025d06a6b7796ec8313095c0da400b83fe0084005811682af501c1f39248823f06a46ea818502ae047c9bb40e583124e7a00cc4c10475001607292c90032001434d8ea6824f001c093841c843705441e842198a6a36aa0a6d019078a0a1c24593532d1213ec404406d80da02ca093c001024d046e003822a812b0d7c1a640898112025200cc0051d4e05343b28e38800b053471c8019000901360cd8b83233e093a00cc19100323a4c00c8cc51982053471b81691d1d006610c811b044a00f422c808d2d460ea428584bf0032064473c83b11cca051caa14019843611640018489044a0064026825f1526170c6bc404d80322e8422c808d044a0ea425f96a30a1600f40268ed322821c3cae9404d807a05341168cb7196a013471f422d8502086a00cc459011a08941d484bf1cf22c2c00c4225829a38e408d96a30a16177c01e82851cf206441168224850b054410d800302360f1401e829900e63334a358ea307a252340cf82471f120aec186411b8436000c2cc814d02350896baf970d2a85086eb6a821883a75c9c244408788de021a0d4c18526a62bdcba087ce82e702341d4415b8bb6165a00cc14d003238fa001c00301cb053471c4019829a074c72140039d36000c002d4471cf1000e0c880030352039410d822502d205ca001c1910b32053400c8e3f196e32d472184a5000e130420e841b0002000c002803d27e6049c4178803091e152c22a401988b2122c285808d03220a0466d8cdd11fa1e948a08e6f02b60614a9d9353003a) (ReplayFast.packedGroup 6 0x2860058065002a0f14049809f0b2a07d404d406580160054049809f013600e405b8f6900ca3d8a038c0711df9027e00583c5016e0a1c10c92d70c5a4d4c0a68105139e5e7a04dc00b0072004c05b800501333c1c78e84c5020e525a049c03900fe3cf2040c2870c7901fe01c8f3900720126786800b016e001402486f7001600e4009812f1df901c6a3c8f1280cb1c2c04980048073034400a401f8bca05ca00dc58502e500560098477003e0264005801b008657cc3d084c30322004c05b8005002a5e2a00dc4c3001601fc00580390036019414c8073002602dc002828723f24b5c05d802100ae0c341ea863f0af6112c23495d9105e208c91882328073095400dc0670986002c00983c500ca0a64039819f291a0c3414380390f4202c48fc816d0eee11dc111801b1ba500e600580b7052a0974165402185ee50e200fc299017e0262009c00b003e04a4005801f0026020401c4013802603ec393801f0f4201c401084810e1e50c2038c00b01f6007c28580c90ae1008600f80fb0a8e007c07d801300e21e82009c00b021a135c005801f002603ec05b95ed0a8615c421a401380160a6400f80730026128c03340138042002c00f80390016026c009801f01f615c42a1829900e60204143824302021a6404f863f0c7a163422480a105e60fe419187270f42136c53d40a1801603ec14c80730fde0c341f683c32e461a5a04fc00f003e020407d83c908be056204dc00b001e004c07d8299003e01cc056810d050e090c96b80a1017604045bc8699003a004412e95e511221e8404f87ff02b2026c09e409f8ae2150c31e8449013e091453d410d8016007c01c402d834215a2009c00b003e03ec2b885430b320a6403980b700ce185c04082870486040408693eb022e004ca8f802c8027002c07d801f00ce0204143810d022e02dc2a18571053201cc121810127d6045430b80050226043c296852108f211f43858c0f187e004c0fe8201178216ec648402d96222bec57f8afd005a2c5208bc24b0dea045a016c3b306d21dbc0164115800a0c3c08a812515fe0c4457e410d80160a6400f807300ce0a1c1218101010203ec2b885430b3202dc002812b08f2044c09b810d061e049412c413780160a6403982870486040405b8b112b664afa095cad50a52014ca8486f5095256cc39186b511390436005801f00ce0a1c040861701f615c42a180b7000a0a6423c91670902143c2608113112e1fac095810d0e22136442d882d2d060eaa095c00b016e0a645898c3d181a4acc1d98279177d045e2f1863c805b143c44b889f0fd64a5c12882eb005903ee0058299003e01cc03382870486040409580210a7e02dc96b91f90176045ca27819901f647c4959833307e104ae005801f025306148fc8038822f002c02c8da08203002c17b8303032a2d1207dc00b0fde2d12032c00b07ae01942cf851281db3da46d48f868193066c9a9828703e502f629d8104815f004400e815f2a5d02ae00580b706e64acc162401f81a2002c01080b7000a007c036cf39008f4e9479e401fa88e002c03680470042044400f80ab078a0a6403980af2a76061429d840926a602d408240af815e04e405e8f12815f02bc86a40b5831a4e143e5406d8016011c088801f01560f1405b92d7050e090c05a8405257e03b416184332a9a25d4aae806c808f0a64039800b0042011c1439353030a03241218111003e02ac1e2830d1b160a5409f826c8193002c96b85410209011e00580b7008e0344010810101561d3400f80b50192459c00281290272045a064c00b0042044405b80c9088e03ec2a08125066a0cb429440fba7be002a064c00b001e0084088801f015602dc244848b06e61504a9d818503ae00749a98137019247c4499867d01f60622064c00b078a0b1cb388da301ea0cd49e540af8eca3c5a023c00b025602bc00f802101561d3405a80b7000a04fc064804702c61504ade83df02ba4354a238f7682bb1cbc53b8b170226430a023c00b004204fc09580af05f2007c055874d016a011a064c00b004204fc09580af05f2007c055874d016a0594023c047001602dc00285410192044c298815d162e1d6c3b18b13065e2bfa064c0c91e39059600580210c8a058c2a08ad714020f7c2588ad282c7002c17c804682bb06ac08985310a822c42095c00b0042459c00f80b7000a04a4095813f801637d42a0930c8273002c097c0b7274a0012095c7651e8904a69d291c8822f1d947b440af8016007c05580b502220f1418680af1c5a1d940688d1c815f002c08883c5003e0084055874d016a0c34364868b0cfa4a2405781172a760614391849d003a03d45f483fd03b234d4a4941178d9e07046bd8d831b1e19140c040af815e04460058057032a02e2057c00b015602d41e29289061a002c36480ab00421d3400f80b7000a044c2988111015e38843b280d11a1102be367872f1c1a012423484a505ae02ba088cb1b161a2c743b3900b163d040600581010172074c0058021017204142a0844727bd04160059727091904060058185004202dc2a08daa803f002c055801f01ef2c8c90440ab80160a0c0cc9352803f002c05b801f004200146e793a51b89007e00580f7003e02e40ca83c5016a0c348f882db2a760084b5180b7000a1504202969f048e0404082821b2f2a02aa082d7952281)))) (q (q (ReplayFast.packedGroup 6 0x2c009800c828b003c1fa41439bea002a09fc0132c3504f600797628273003c1f740bb8176002a09bd2f1001504c60098d70825f004c6b9412d80264132095c013209104a60098f50824b004c85741178026464208ac0132155043e0098cfc821b004c6f84107802637ba082c0131bd504060099192819b003c06640fb80260a3a07bc0131df103b6009841081ab004c20940d180260992067c01304cd0326009826e817f004c8be40bd8026429a05cc0131bcd02de009823e816b004c11e405180a2002a058c013048102ae0098f228143004c87c409f8026420a017c00f005d026e9a9800a813302e40054095a492002a045c0131e99020e0098f488103004c787407f80263d3a032c0132129016e00984110a92051202cc0132a2d015e19a861880a7002c00781568093002c00981fa808f002c02c8205249100e6009912d02a63c3a019c01305ea0c04209401f801e002c203808b26a5006e00585e10035005e0098268802b08c478940138016004c01c80470322405426280151606005c00f96a30a1602dc00280332a85011e01c80470016007c00b96a30a1602dc00280150066004c80a84c51606550a023c00b053201cc00f83c5002e482403280470092097c6bc97050b864f2c30687090016005c00f96a30a1602dc00280150066004cae987a509823572024c0470092002c2019705048e0be414c807300ca0f14934805703ba05b4005801f002e5a8c28580150122004c05b800500a61c6c6a0888080af5c14123814100a70f4400a4049801e002c00f8047002e11641c89327031e004c0328095053201cc1e296a327961b3433e86870d161b241c2872524fe134c1d4805301ce07340ec804880a7003c005801f0026005c22c8065012a4c9cb5181db03a201262e893530c0a24d2023c00b003e03dc00b4039801602dc0028015035600cc0098b0329d2016c3db816d12625a6c05c401f8016005c1c88066802f00543b28013002a05d40058039003e0fcc20180150296064414c8073002e0f1471093ca8073064400a80131aca358483b816920c9007e0058191016e001400a80330296007c00c84ac803f002c00a814b098a064414c8073016e00140198065078a005c710947d2a865e1c9e5926910420f44285820d240207948a2816d06c204b200bc00b016e001400a80330031005601c800b008e005400f828726a605b496b80450722014c1218017078a004c7828d111eca3c6ca2285c71eed011e0058015003e4b5c02b828726a6014c121801305e20bcc01080b1013e4afc14a80d100fd007e00a80d1002e3d040058013016e001402381910132005402396a30a16007c0058191002602dc0028efd1e26177401b905a803f11ac00f8cf90091018e0a380628093003c0058299002a01cc02381912d4602840cf8c6108b205fc3a48013012a523428583c5061a47c416d80490d021c949508bd10db90126007819102d646c422c817f03de174c0248a211e12018c78f404982d646c49f5832f06ae3bec0d68f10808f002c00980b7000a011c04080491e025b9c78b40819ec23bf4789817100e1011e00580b7000a007c040829900e60f14009806527965c1412f80471ec21c6cb0a4047801602dc0238004810334049d28d08803f002c07b8014802f005c00f80658372002a00fc01500ca122404080d1003d0206591800a803f002c00a801700ca007c2f3829900e60f14b82800b05f20834136401f801600542f3801700a60a640398191078a004c9e586870d121a2c269801e80cb002c00a801700a60a6403983c508b601949e5830b0155019600a801700a60644201808100ca14ec9e786df0209019600b8191002a116c04180810806179c02987270e9a01949c54093a2824e947aa4065801602dc00a801700a6001411b83332e4e0e2c03240818016004c0418015249602e422d80170bce020429d81cd09061c9c049826d2e09024e00582f9002a116c00b85e700a60f1405b813106c63cfc1948b190285020600580150172492400b840305ee014c14c807303220f1405b848d0102318c05a84328103002c00a845b0bce005c02992490106100c17b829900e606441e28093016a1c9c040802d8a4600b2049c00b002a2c8c24640838016005c17c80150bce0a6403983c50419020600a801700a602fa032c0ed1f01014e00592d7053201cca8e84a303220f140e98449019e02042c9868f017a1d2a00bc00b0072005403280b7002e0a64039848b01264c24029948d033e47c41e2840501621da438482c7048e004c00280830a4a40547898b391e39020e0058013016e001401b95d30106131477a405380160054049948d00720a640328073033e005c2459309088e179c04d80bf0e1631d40df8053267d02fe0058013016e00147848f6916723e1a04dc00b078a0c3414392bf052a01feada809a802f002c01c8015012614d4285807f002602dc002803728fa209c91980bf202a0a4c19d8016817f1314b9e80d51e3d02ae005829900e60f1400980b7000a0c346748d0116723462050c00b053201cc0cf948d078a004c9a980ab02da026ca228ce928f233c204dc00b24920f1400982f9046e0a54162816b112202ca040c0810015022678c94791e0501960058093002a02dc10c80150126027c04d85d50072004c032846b01423c6478180891f01) (q (ReplayFast.packedGroup 6 0x109c0b280230daa4112011c8b515710016021802303560644053806d1a263ddc6878005026e3df47b2800728f63cba053c0a70196050c028816501fe05ec08b40cb835603fc09e40a781fe032a050c0510132053405a803f0206558200dc4590bb6006c9e64023814e004c01180a1029214449188159104e48cc50d939f02ae050429d8401023a079a050c1912676022a011c0a7002601440b2819101ae04b401180a081af0244053801300a202640b681650bce0524a7880d70e51029e0d580a7025204ac0a4806d04a604f20a4c12b0bce014404c816502da05240a190ed0456208442786f101ad052607290ed028704dc002412b8bce010a094c5e70086029c918882724664e7c410884f049a050c2f381ab027a014404c878301af00640288041023a00140a68077026e011c05b812b0e35029e0c8801902521594126923110524ad49d191670a76035c02880b5008204740028077026e085c02380b7031a52640cb82f9066619e40f480a71139035e12685e703564b2406b41438356050c0b28051027b4b240364129832204a481681432b163caa094c1910136092479540d7808601b2002c041023a0012005c06d0026009400580d722a64e948b240d7802600940368129006e035a094c00b116a07dc8f093a52385002e0058ba10ca6459c9d29154801711645d0801f032e122c5788ad30a1604a46e787a5001640f2094c72f09d653c48aa406d804a01b2075c5232ba5035e22c8ba102ba482415b84bf0832142cae985b50e1253da03ec653030100960c880251e1901ce03e804a80c74eb40ea4025832202a4009401981d6018c0a094530d261a14178801908b2122c03980250252064429d81d72aee1b9406b412985e20bfc07789fb0226229c676407385aa2a2c1698a7906a20d7454e8acb03b21e3c0944019808604f4031814128a601cc56084830032229c6884073914e510c292819119d900660399453158e197c0758063028200dc4538d1b00324064683413da8a62aba075c051008204f2031d45305fa0bc416980eb1b4e039c0088041013201740e78073158e018c51e40eba8a60bc417f82d305b203aa0a3c4590c0e05ca075c0e701d603bc020412985e20bec06a4123a10e4e9484541038306072403b40ff848e01a4356800c80a701440908052811b1314a3c814702da525c028809880d70bdc07f80f9024601da02cc2f9017601440208121013201dc02c80c9064a040c2a9836680cf044405d830c80c70aac54e404b811a012c0c880ed001a06440b591b118c2032402c8a0a8097018c0c8804b00a20264033816d1e2251e477d4067832201440b591b100ce02640c88f0701ee405429283dd16ce034c177406780a202640b6819128f23c32025c1911e1a004c0c891b10095018e0c880631e19012e0259497098a3bea031c525032246c40b5861700ce018c0358a170a6a016a035c191010204a40098c610006055c07e80ed084e01fc36a8b6a80c706448d885d500d6020407b806308d6020a035c19100d63c440f8901480d717540358efb00c611ac7aa406b8a4a01aa0a2c2f505e603ea05ac051012902c602880410132025403dc07b161e001202ec05d016901e602e80b0800b01e4002407b80f6001203bc0770009046608c800482430484002407580ea001209bc42b0009047608e8004807f00fc002404180820012028c051000904ae17c819c80b706ac02d410385e6040a08fc1e10025045ea9981a6820b31b4009401d818a007204bc0970311015e3648056814b02940ac41018efe173a069c191032902fe5ef818e80f3014403c407b80a201ea03bc05100ed000eb648002817324f4006409ba676003202ac32b01a9010e0bb800c807300e40aa81588027004c05f850b0026003422d80bf2c2202e40218535098213140964043801a004c22d94c12c22010c8fe933b013602fc05c84bf02e658340ac80ed0a822a4404b805501ea055a04bc09702c102fe986800c81730034009845b24d6050415a409b801a004c22d926b028200dc986809b02ba12fc2859542813700340bb801280ab4fac0a4404f89e613ec0a2809a8027004c041804f274a022a027c0130322020402a804f0171015600981910102015405cc0c3268a03da009c013032202e405f8105001604b40a580d30322045c0068105001604b40a5807316720f44080819b17bd034e0c8800d020a002c09684c5006e2e843c681568173004c01b93a50172002c00c814b0255004e08f943f0122004c069411fa88e02f2084c45127d24ffa009c013028204dc58140d3a74a0452061c1ab0212051c07b40ad82ba067a006c0ad0019029e069802e803b007406181868027004c13a400b8016004c08f405f8026017c005400f8026002c00780a682c30584005419f802619b4005417382e6002a0cec20d0015066e108800a8147028c00540038026000a0ccc01304fe002a04bc00f012d0276007809c832f0f7c0054195802606f20c7c01308c5048e00780130245063600994108313003c0c741879036002a07ec01301f9061600784e88213004c084418380264d720bfc01316d9059e007816680d3004c034417d80261e7a0bacb79001505c6007890482df004c1034165aa76002a0b1c00f15d505761b8800a82b3004c8964157802644ea0a9cb1900150536a03800a801b) (ReplayFast.packedGroup 6 0xae02080510d5209ec0154055808219f41738055018a057c088805301c50156173802d0e3a19fc0288099008224f400f81ab07b2028c1d3801700d631840c3404f946a0aac540403f8026291c1558aec80430884010402b80a20534033802a80770064091403780223d12016c011003e03f449e94471e8900ae02880f9033d007e065800d003e0d3c015801b1e1900ae0168063005500b601680a9005500ce8698d871b0a05a4860402d803e00b4786402b803e0034009802b010200b622d803f0c4100ae1a7802b024a3ebc04f402b80220034098812f02ae00d46308081004b04540b480bc803f0194006801f212e00ac285802d004a14d484e402d898200dc15a836f2ba5009601b850b0a820094037858b20b64052015c01f261a015200fc3d9212e007c006802d012201440a68099016a0324015819f0306082c02880410016058c35480cd068a0d52015c00d07b2425c00f802d0122032400c802b062e004405d8051029a0444019830d055e3782019c11100a202ec02086a900b24d2c0f5402d805a010c78d402d808600646788ceb19de02c409b804b1e323c4c08d8f16803f003484b801f00a202640b6802300963c4c78b87410e021bc2011c011000601440418c612149007e4659794803700d402140118ea2003400f8247002203fc1d6801b01420034002801b004602d200dc751001a007c07f8011048e0eb400280130036004c006801f00220014123802d0d5a013c1f280d3154d00b60098751001a007c07f8011048e0eb4002802d003705d4019801b01f60a6a016c751001a007c07f84590202004400280da8047004400f8247001a1d4407f8459075a04040a2802301e90046065801f002200b4028809902da013c01d805b02a2023ca93405b803e0044065804f001a00b4028809902da03fc001805b21da3c9ca3c809b1dea01cc795405b8076007c07f800d005a000c00887391e7d00ee065801f0022013c07f800d005a000c384803b015601fc01e85610a56156407580c3098201cc045403b8a5600ec0a895550839013e0708064805b0044065801f00260384008800d0026007c3a880ff08b204041238019005a066402d8721009e004c006801f01fe116409c87510202032c24488b500be180c0308353242e051405340618066006c063815b0b91017e006845909121d44080801f048e00643078171010e121c06a8352809f176c0c286390a9e0e22016c01f01fe1d4406580610a56004c1f280cb0ea200b40ba80ed0066008c196805f015e067a016c7510a822a82008c00d003e03fc22c81390196091c3a891fd24de00d4008810307420d3c04a93dd06b1007e0068005012e00343a880b9013a04a422d801f009e00b409c87250d560d4a016c00d003e1d4422d804f005a004c07a955d01e224cc06982ab0ede2922016c00d0ea2041407a401f801a116c09487510a82007c059802c813b025c04e80d081675a8c393409d8172025c08e809d0166036401293730025036600980d307ca0092069c00d0ea22aac3aa876d155a2a840278483153502ce3a883a3073e034c0d9921701ce02cc17a925101b202b412540d38ea2003408e811706a502760068751022e014404c809d002e034c15b409d8ea20034082809d01e9041602080190d920414091c137016102760068051013201043a883a3073e048c29484f5028e006409580b1090602740b9412b8cfa1a1c39141238d5606cc5d1411d823a1d442a08529005a1aac0d993eb242e0e8c1c682f701ce02cc0c38495093904760068751003e116400b40db8a8200b205cc097001a1d44076802300360e64197832d023a02e43a885410016004c16680db043a14c4091412984c6010a05cc751012e04fc00680ed00460cbc196811d017205d40be80b30066132404c84f5015a005a08ec11d009e116c08bc117002d0476011832d065e05fc2a085ad12a504163748335066601da04bc097020a298a04bc00d0ea2025c080c04f003d025e52e800d08b2025c52887750ede297c0808a60812f032c006816f14be294c3b9848314b1013e04b804f0915045e22c8097009e0ada082ca5d0eaa1d6c3b18a6114be593452840d585f20c1406a4103873603b207cc20b0d5103864658f0c81af03e407740cb800a0032050c003014202d2063c32f0045029e24485c5054102860a286e8810f16fc5324083812a026401f9561001e01ac0ae8135030d01f632d864f000a01f40288099010633bc6758f1b1e263c7415b80d30bb605742858f17002a12fc00380e10836214c2d384b681070014054407d800a015603688cb0279008e0ba80d4803705d402a400b808201da002c191000a11645d0801f00160144001809902ca05b40cb801b0142008c041808700fe3d8c7ba807d1f01021e04391670b5241d2043c50d29e2418c8e294dd0e02021a041d1e1238653c47bf4023832200145d0800b00a2059422c8003013205b400f801b0142008c2918041023a01dc02380ad097e020c01d95430282037406386870cfe054c5d14083823a010403b9259032201440b2809902da008c36a80a701063d9c7b086651955029e028809902da064404d808b1ef2064c795409b8de204ec3c54023a2ce008c7c38f690de24ec4a0140238a1a53c43d29068801700145d081ab0136002c0368599114e04140a0814b008a))) (q (ReplayFast.packedGroup 5 0x1f643d880292aca05b40228098807301b406590990196001401c93a521390036b51800c8047008c006405381060032027c07d0019005e00b807a809704dc006404984420032023cc610019000e001800c807f2e84006403b965a003201cc4f9001900d622c800c801f003c0e1401180223c7a016c00f187100ae246800c8053003c0e2402780224112010c00f0559007e00890f2803714d400640058022003400290a48027004c065802680330234782401780320032007c00d003e06ac1ec802d001e005c00d802107ba00ac021801f035600b4007801707b2006c01083dd005601040288035005200bc00e804b00d2086a01ac10d021e096cbca40298052005c020800f0062002c01c803501c500e600b80290062002c05a820b003e06ac016800f07b2006c01083dd0056014404c814d008205ac099811112ea03a406492510af203ca01ad40f280900c6020811900a500ae0288099008202d400c845918c2122400e808302ce00bc01c820b015a351406e811900a601d402b89a3020d008600b80510132010405a800f005a007c0d583d902b2008422c803518c2122400e802f041602b46a280dd0232014c03a8b210de500860218017001e0f64016914502b2006c0108221115245040cb80cf14ba196c52b84a52345008600783d9005a451400b801b014a03248a280bf14b9006e01d8003055d005e00f800f00260f7400d94470096024a007c021001e01e4009801f03560f6402a802b002e0124027401780220084007807907b2004c150811f2a5a0d3c0168017007e07e42d0814f1486062c1ed40178042003c03c8013127a005c0108013001e54b403c801f07c60d3c01685e70e3e5a8c52487850d4e595452587a70dda2314018400f802200841a7802d0b32011c02c871f00b6013c0fc803f0db6003a02dc021008e01540158013003e06ac1ec804985ca0e7437981af036e05e406b8084801f00b4630819707b213fc9048459003e004c150801903561b7c06085bf0092182c0778109010a06dc0d886f302f2037c007404f809e004a023c0110b32007c010834f005a011c02e86df05ca0cc402d81f913ed016e010804700ba0cc41dc801e80b30084009893d002d015600982a505522912015c6fb0025005e07f80170df50086010803b000604dc36693228043014404c814d008202d4016801f035600ac02a815f004201dc02c80cc8043014404c814d016a011c0c18021016d00ae05a801905ca00ac02d800b008e02da02dc0510132053405a816300b352fc1058221033d015602a80510132053402080b5127a00b400c801f03560f645d18121005652fc63080170749) (q (ReplayFast.packedGroup 4 0x1401c8013008a006c00b803b260d0026014801300ae000c0268191009601c40448f0d0012023478340078026001400d802b00960122001c00700063cf2003c0010085000e01480390026015c00080510196010400e802f0416000c02580070062002c00680711ec63d9408880e512ea5562006c0570de221a4435882310622b7c20e400780021b0468a8d011962046c68640038072004c02280170d9e34041c28c4c800300a4002801300060034023803f00a63cf40148057000a004c01f8003008e014c006800700021074410884f26be3ce2000c029000a015c0098007007e000c0238053001a000401e83bb1e4d003602b8007001a142c0a89557253a003a003c005000e0b4401f8047002204bc01240118052015402b80050026001c01f88cb0006011c0298033259e013c414882125b6213c010821f00221bc48434011800a00fc023908a800f00a40098005006a000c0238197007e014c0068f191e2e02046758cef1e26013c00a8007137e00b420d81270f1e042a002c0130196001400f80110046010a00fc00500b2004c01480370196000c029804d003e20640134037800a00da02cc043006d0016a23800480af05b4022405584e200e2028c0290299011601480988073004c05a402980a2004e009803902261494a3e88271056) (ReplayFast.packedGroup 1 0x92c90005000600080fe800700040218013008200a40008003000a001c02681910016002400c8f1a801700a4001804d0322020404680f6800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37751 : (runProg 6 (evenMask 217) (s37751,get4 s37751 0) p37751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h46 h72 h74 h82 h85 h98 h99 h103 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s37751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z7149,(R u1 Z3 1)⟩,⟨(R u27 Z954 27),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1648,Z5496,Z1648,Z1648⟩,⟨(R Z2779 u38 38),(R Z6585 u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z193 u72 72),Z3795,(R (R (R Z7398 u21 21) u82 82) u85 85),(R Z193 u72 72)⟩,⟨Z1181,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1181,Z1181⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z5813 u42 42) u120 120),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2932 121),Z6789,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4014 u8 8) u42 42) u72 72),(R Z7517 u82 82),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),(R Z5013 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2429 u103 103),(R Z6068 u99 99),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3144 121),Z6927,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z750,Z4448,(R Z7657 u99 99),Z750⟩,⟨Z1528,(R Z5174 u120 120),Z1528,Z1528⟩,⟨Z2606,Z6319,Z2606,Z2606⟩,⟨Z3293,Z7033,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,Z7305,(R u65 Z27 65)⟩,⟨Z1005,(R (R Z4767 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R Z5663 u36 36) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨Z2813,Z6680,Z2813,Z2813⟩⟩,⟨⟨(R Z296 u72 72),Z3835,(R (R Z7420 u21 21) u85 85),(R Z296 u72 72)⟩,⟨Z1208,(R (R Z4852 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u44 Z2171 44),(R Z5857 u120 120),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2948 57),(R (R Z6810 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4046 u8 8) u72 72),(R Z7558 u82 82),(R u74 Z605 74)⟩,⟨(R u27 Z1404 27),Z5065,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 (R u44 Z2446 44) 46),Z6109,(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,⟨Z3202,(R (R (R Z6946 u21 21) u82 82) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z771,(R Z4560 u36 36),(R Z7700 u99 99),Z771⟩,⟨Z1545,Z5286,Z1545,Z1545⟩,⟨Z2652,(R Z6372 u82 82),Z2652,Z2652⟩,⟨Z3322,(R (R Z7069 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3670,(R (R Z7329 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1038 u82 82),(R (R Z4793 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1887 37),Z5737,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R Z2858 u103 103),Z6723,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u1 Z417 1),Z3876,(R Z7457 u99 99),(R u1 Z417 1)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z4869 u8 8) u42 42) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z5973 u82 82),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z2999,(R Z6852 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4178,(R (R Z7583 u21 21) u85 85),Z671⟩,⟨Z1476,(R Z5092 u36 36),Z1476,Z1476⟩,⟨(R (R Z2484 u108 108) u110 110),Z6234,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3247,(R (R Z6968 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z800,(R Z4636 u120 120),(R Z7791 u99 99),Z800⟩,⟨(R u27 Z1572 27),Z5401,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2688,(R (R Z6408 u21 21) u85 85),Z2688,Z2688⟩,⟨Z3384,(R Z7092 u82 82),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3746,(R Z7365 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨Z1137,(R (R Z4811 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1959 37),(R (R Z5779 u36 36) u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2875,Z6746,Z2875,Z2875⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z3982 u8 8) u72 72),Z7487,(R u74 Z504 74)⟩,⟨(R Z1330 u10 10),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z6026,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,⟨(R Z3099 u108 108),Z6889,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z705,(R Z4298 u120 120),(R (R Z7623 u21 21) u85 85),Z705⟩,⟨Z1509,(R Z5129 u42 42),Z1509,Z1509⟩,⟨(R u34 Z2557 34),Z6281,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3272,(R Z7004 u99 99),Z3272,Z3272⟩⟩,⟨⟨Z826,(R Z4696 u120 120),Z7844,Z826⟩,⟨Z1622,Z5462,Z1622,Z1622⟩,⟨(R u101 Z2738 101),(R (R Z6448 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3508,Z7115,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z7165,(R u1 Z9 1)⟩,⟨(R u91 Z971 91),(R (R Z4752 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,(R (R Z5547 u36 36) u120 120),Z1652,Z1652⟩,⟨Z2797,(R Z6592 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3813,(R Z7403 u82 82),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1193,(R (R Z4838 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z5822,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2936 121),(R (R (R Z6793 u21 21) u82 82) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z560,(R (R Z4022 u8 8) u72 72),(R (R Z7531 u82 82) u99 99),Z560⟩,⟨(R u91 Z1391 91),(R Z5022 u42 42),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2434 u103 103),Z6084,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3158,Z6931,Z3158,Z3158⟩⟩,⟨⟨Z754,Z4472,Z7663,Z754⟩,⟨Z1533,(R Z5183 u120 120),Z1533,Z1533⟩,⟨Z2621,Z6336,Z2621,Z2621⟩,⟨Z3300,Z7053,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R (R Z7311 u82 82) u99 99),(R u65 Z31 65)⟩,⟨Z1013,(R (R Z4777 u8 8) u72 72),Z1013,Z1013⟩,⟨(R Z1791 u33 33),(R Z5678 u42 42),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2821,Z6700,Z2821,Z2821⟩⟩,⟨⟨Z320,Z3854,Z7426,Z320⟩,⟨Z1216,(R (R Z4856 u8 8) u72 72),Z1216,Z1216⟩,⟨(R Z2219 u108 108),(R Z5869 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z6816 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,Z4100,(R Z7565 u82 82),Z621⟩,⟨(R u91 Z1424 91),Z5073,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2450 46),(R (R Z6117 u21 21) u85 85),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨(R Z3209 u110 110),(R Z6951 u82 82),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z775,(R Z4592 u42 42),(R Z7704 u99 99),Z775⟩,⟨Z1549,Z5361,Z1549,Z1549⟩,⟨Z2660,(R Z6388 u82 82),Z2660,Z2660⟩,⟨Z3341,Z7074,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,(R Z7334 u99 99),(R u1 Z92 1)⟩,⟨Z1106,(R (R Z4797 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1892 101),(R Z5749 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2863,Z6729,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z443 65),Z3881,Z7463,(R u65 Z443 65)⟩,⟨Z1254,(R (R (R Z4873 u8 8) u42 42) u72 72),Z1254,Z1254⟩,⟨(R u101 Z2313 101),(R (R Z5977 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6858,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z679,(R Z4240 u120 120),(R (R Z7587 u21 21) u85 85),Z679⟩,⟨Z1496,Z5099,Z1496,Z1496⟩,⟨(R u57 Z2490 57),(R (R Z6241 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,(R Z6973 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z804,(R Z4660 u120 120),(R Z7795 u99 99),Z804⟩,⟨(R u91 Z1586 91),(R Z5408 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2695 u120 120),(R (R Z6418 u21 21) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3390,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3752,(R Z7369 u99 99),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4815 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1969 37),(R (R Z5785 u36 36) u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2879,Z6768,Z2879,Z2879⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z3990 u8 8) u72 72),(R (R (R Z7493 u21 21) u82 82) u85 85),(R u74 Z509 74)⟩,⟨(R Z1355 u82 82),(R (R Z4895 u8 8) u72 72),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2392,Z6040,Z2392,Z2392⟩,⟨(R Z3103 u108 108),Z6896,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z714 74),Z4314,(R (R Z7627 u21 21) u85 85),(R u74 Z714 74)⟩,⟨Z1513,(R Z5144 u120 120),Z1513,Z1513⟩,⟨Z2563,(R Z6295 u82 82),Z2563,Z2563⟩,⟨Z3276,(R Z7008 u99 99),Z3276,Z3276⟩⟩,⟨⟨Z830,(R Z4712 u120 120),Z7851,Z830⟩,⟨Z1631,(R (R Z5469 u36 36) u120 120),Z1631,Z1631⟩,⟨Z2754,Z6474,Z2754,Z2754⟩,⟨Z3515,Z7124,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,Z7172,(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R (R Z4757 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1656,(R Z5582 u120 120),Z1656,Z1656⟩,⟨(R Z2803 u120 120),Z6612,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z247,Z3820,(R Z7409 u82 82),Z247⟩,⟨(R Z1197 u85 85),(R (R Z4844 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),Z5845,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),(R Z6798 u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z582,(R (R Z4030 u8 8) u72 72),(R (R Z7537 u82 82) u99 99),Z582⟩,⟨(R u27 Z1395 27),(R Z5038 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2438 46),Z6090,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨(R u46 Z3175 46),Z6935,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z759,Z4526,Z7679,Z759⟩,⟨Z1537,(R Z5189 u120 120),Z1537,Z1537⟩,⟨Z2642,(R (R (R Z6350 u21 21) u82 82) u85 85),Z2642,Z2642⟩,⟨Z3309,Z7057,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7317 u82 82),Z35⟩,⟨Z1022,(R (R Z4784 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R Z1867 u98 98) u99 99),(R Z5716 u36 36),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨Z2830,Z6713,Z2830,Z2830⟩⟩,⟨⟨(R Z324 u8 8),Z3861,Z7432,(R Z324 u8 8)⟩,⟨(R Z1225 u8 8),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2230 44),Z5878,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),Z6824,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z645,Z4130,(R (R Z7570 u21 21) u85 85),Z645⟩,⟨(R u91 Z1428 91),(R Z5084 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2454 44),Z6128,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3232,(R Z6957 u82 82),Z3232,Z3232⟩⟩,⟨⟨Z783,(R Z4610 u42 42),Z7731,Z783⟩,⟨(R u27 Z1554 27),(R Z5377 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2673 u36 36),(R Z6392 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3359,Z7080,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,Z7340,(R u65 Z115 65)⟩,⟨Z1110,(R (R Z4802 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1901 101),(R (R (R Z5757 u36 36) u42 42) u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2867,(R Z6734 u82 82),Z2867,Z2867⟩⟩,⟨⟨(R u74 Z491 74),Z3885,Z7467,(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4877 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),Z5986,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,Z6876,Z3052,Z3052⟩⟩,⟨⟨(R u46 Z686 46),Z4252,(R (R (R Z7602 u21 21) u85 85) u99 99),(R u46 Z686 46)⟩,⟨Z1501,(R Z5111 u120 120),Z1501,Z1501⟩,⟨(R u121 Z2519 121),Z6248,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,Z6979,Z3264,Z3264⟩⟩,⟨⟨Z810,Z4670,Z7810,Z810⟩,⟨(R u91 Z1596 91),(R Z5412 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2699 u120 120),(R (R Z6434 u21 21) u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3463,(R (R Z7104 u21 21) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z182,Z3757,Z7375,Z182⟩,⟨Z1148,(R (R Z4824 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1973 37),(R Z5799 u42 42),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2884,Z6775,Z2884,Z2884⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4000 u8 8) u72 72),(R (R (R Z7499 u21 21) u82 82) u85 85),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,Z6044,Z2406,Z2406⟩,⟨(R u57 Z3112 57),Z6900,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z728,Z4344,(R (R Z7631 u21 21) u85 85),Z728⟩,⟨Z1517,(R Z5151 u36 36),Z1517,Z1517⟩,⟨(R Z2589 u82 82),Z6301,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3280,Z7014,Z3280,Z3280⟩⟩,⟨⟨Z898,Z4724,Z898,Z898⟩,⟨Z1636,(R Z5475 u42 42),Z1636,Z1636⟩,⟨Z2764,Z6484,Z2764,Z2764⟩,⟨Z3547,(R Z7137 u99 99),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7298 u99 99),(R u65 Z23 65)⟩,⟨Z990,(R (R Z4762 u8 8) u72 72),Z990,Z990⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5596,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2807,Z6620,Z2807,Z2807⟩⟩,⟨⟨(R Z272 u38 38),Z3828,(R (R (R Z7414 u21 21) u85 85) u99 99),(R Z272 u38 38)⟩,⟨Z1201,(R (R Z4848 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u121 Z2109 121),(R Z5853 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),(R Z6805 u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4038 u8 8) u72 72),(R Z7543 u82 82),(R u74 Z593 74)⟩,⟨(R u27 Z1400 27),(R Z5043 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2442 44),Z6096,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3193,Z6942,Z3193,Z3193⟩⟩,⟨⟨Z764,Z4542,Z7685,Z764⟩,⟨Z1541,Z5211,Z1541,Z1541⟩,⟨Z2647,(R (R Z6365 u82 82) u99 99),Z2647,Z2647⟩,⟨(R Z3315 u120 120),Z7065,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R (R (R Z7323 u21 21) u85 85) u99 99),(R u1 Z41 1)⟩,⟨Z1034,(R (R Z4788 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1879 37),(R Z5728 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z6718 u21 21) u85 85),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3868,Z7441,(R (R Z348 u72 72) u103 103)⟩,⟨Z1232,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1232,Z1232⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),Z5957,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,⟨(R u121 Z2980 121),Z6836,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z666,Z4158,(R (R Z7576 u21 21) u85 85),Z666⟩,⟨Z1447,Z5088,Z1447,Z1447⟩,⟨Z2471,Z6156,Z2471,Z2471⟩,⟨Z3240,(R (R (R Z6962 u21 21) u85 85) u99 99),Z3240,Z3240⟩⟩,⟨⟨Z793,Z4624,(R Z7775 u99 99),Z793⟩,⟨(R u27 Z1565 27),(R (R Z5386 u42 42) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2681,(R Z6400 u82 82),Z2681,Z2681⟩,⟨Z3376,(R (R Z7086 u82 82) u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,Z7349,(R u65 Z126 65)⟩,⟨Z1114,(R (R Z4806 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1934 101),(R Z5771 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2871,(R Z6739 u99 99),Z2871,Z2871⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z3974 u8 8) u72 72),Z7482,(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4886 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z5999,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,⟨Z3074,Z6882,Z3074,Z3074⟩⟩,⟨⟨Z699,Z4264,(R (R Z7608 u21 21) u85 85),Z699⟩,⟨Z1505,(R Z5117 u36 36),Z1505,Z1505⟩,⟨(R u121 Z2532 121),(R Z6260 u99 99),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,Z6988,Z3268,Z3268⟩⟩,⟨⟨Z819,(R Z4680 u120 120),Z7814,Z819⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u37 Z2714 37),(R (R Z6441 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3472,(R Z7109 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3784,Z7390,(R Z189 u72 72)⟩,⟨(R Z1170 u21 21),(R (R (R Z4829 u8 8) u42 42) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5808 u42 42),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2916 57),(R (R Z6780 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4008 u8 8) u72 72),(R Z7507 u82 82),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),(R Z4957 u42 42),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2415,(R (R Z6052 u21 21) u85 85),Z2415,Z2415⟩,⟨(R u121 Z3137 121),Z6920,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z739,Z4364,Z7640,Z739⟩,⟨Z1521,(R Z5162 u42 42),Z1521,Z1521⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6313 u99 99),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3285,Z7029,Z3285,Z3285⟩⟩,⟨⟨Z909,(R (R Z4740 u8 8) u72 72),Z909,Z909⟩,⟨Z1643,(R Z5480 u42 42),Z1643,Z1643⟩,⟨(R Z2774 u38 38),(R Z6500 u99 99),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3566,(R Z7143 u99 99),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7150,(R u1 Z4 1)⟩,⟨(R u91 Z964 91),(R (R Z4748 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,(R Z5538 u120 120),Z1649,Z1649⟩,⟨Z2784,(R Z6586 u99 99),Z2784,Z2784⟩⟩,⟨⟨Z194,Z3799,(R Z7399 u82 82),Z194⟩,⟨Z1182,(R (R Z4835 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2048,(R Z5814 u42 42),Z2048,Z2048⟩,⟨(R u121 Z2933 121),Z6790,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4016 u8 8) u42 42) u72 72),(R Z7518 u82 82),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),(R Z5014 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2430 u103 103),Z6070,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3149 121),Z6928,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z751,(R Z4456 u120 120),(R Z7658 u99 99),Z751⟩,⟨Z1529,Z5176,Z1529,Z1529⟩,⟨Z2613,Z6332,Z2613,Z2613⟩,⟨Z3294,Z7034,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R (R (R Z7307 u21 21) u82 82) u85 85),(R u65 Z28 65)⟩,⟨Z1008,(R (R Z4768 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5670 u36 36),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2815,Z6690,Z2815,Z2815⟩⟩,⟨⟨(R Z297 u72 72),Z3837,(R (R Z7421 u21 21) u85 85),(R Z297 u72 72)⟩,⟨Z1210,(R (R Z4853 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u44 Z2172 44),(R Z5858 u120 120),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2950 57),(R (R Z6813 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z608,(R (R Z4048 u8 8) u72 72),(R Z7559 u82 82),Z608⟩,⟨(R u91 Z1421 91),Z5066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6111,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨(R Z3205 u110 110),(R Z6947 u82 82),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z772,(R Z4568 u36 36),(R Z7701 u99 99),Z772⟩,⟨Z1546,(R Z5318 u42 42),Z1546,Z1546⟩,⟨Z2654,(R Z6382 u82 82),Z2654,Z2654⟩,⟨Z3326,Z7070,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3689,(R (R Z7330 u21 21) u85 85),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1039 u82 82),(R (R Z4794 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5739 u120 120),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2860,Z6726,Z2860,Z2860⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3877,(R Z7458 u99 99),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4870 u8 8) u42 42) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z5974 u82 82),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6853 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z673,Z4186,(R (R Z7584 u21 21) u85 85),Z673⟩,⟨Z1483,(R Z5093 u42 42),Z1483,Z1483⟩,⟨(R Z2485 u110 110),Z6236,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3251,(R (R Z6969 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R Z801 u8 8),Z4648,(R Z7792 u99 99),(R Z801 u8 8)⟩,⟨(R u91 Z1580 91),Z5403,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2689,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2689,Z2689⟩,⟨Z3385,(R Z7094 u82 82),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3747,(R Z7366 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨Z1141,(R (R Z4812 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1960 37),(R Z5780 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2876,(R Z6765 u82 82),Z2876,Z2876⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z3984 u8 8) u72 72),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u74 Z506 74)⟩,⟨(R Z1331 u10 10),(R (R Z4891 u8 8) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2382,Z6028,Z2382,Z2382⟩,⟨Z3100,Z6890,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z708 74),(R Z4300 u120 120),(R (R Z7624 u21 21) u85 85),(R u74 Z708 74)⟩,⟨Z1510,Z5135,Z1510,Z1510⟩,⟨(R u34 Z2558 34),Z6282,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3273,(R Z7005 u99 99),Z3273,Z3273⟩⟩,⟨⟨(R Z827 u72 72),Z4700,Z7846,(R Z827 u72 72)⟩,⟨Z1623,Z5463,Z1623,Z1623⟩,⟨(R u101 Z2740 101),(R Z6457 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3509,Z7116,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3591,Z7167,(R u1 Z10 1)⟩,⟨(R u91 Z973 91),(R (R Z4753 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,(R Z5556 u42 42),Z1653,Z1653⟩,⟨(R Z2800 u120 120),(R Z6594 u99 99),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3814,(R Z7406 u82 82),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,(R (R (R Z4840 u8 8) u42 42) u72 72),Z1194,Z1194⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R Z5834 u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2937 121),(R Z6794 u82 82),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z565,(R (R Z4024 u8 8) u72 72),(R (R Z7534 u82 82) u99 99),Z565⟩,⟨(R u91 Z1392 91),(R Z5026 u42 42),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2435,Z6086,Z2435,Z2435⟩,⟨(R u46 Z3172 46),(R Z6932 u82 82),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z755,Z4502,Z7664,Z755⟩,⟨Z1534,Z5184,Z1534,Z1534⟩,⟨Z2624,Z6338,Z2624,Z2624⟩,⟨Z3302,(R Z7054 u82 82),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7312 u82 82),(R u65 Z32 65)⟩,⟨Z1014,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1014,Z1014⟩,⟨Z1863,Z5693,Z1863,Z1863⟩,⟨Z2824,Z6706,Z2824,Z2824⟩⟩,⟨⟨(R Z321 u8 8),Z3858,Z7429,(R Z321 u8 8)⟩,⟨Z1219,(R (R Z4857 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z5870 u120 120),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z6817 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z640,Z4104,(R Z7566 u82 82),Z640⟩,⟨(R u91 Z1425 91),Z5076,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2451 46),(R (R Z6118 u21 21) u85 85),(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨(R Z3210 u110 110),(R Z6954 u82 82),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z777,(R Z4594 u42 42),Z7724,Z777⟩,⟨Z1550,Z5367,Z1550,Z1550⟩,⟨Z2662,(R Z6389 u82 82),Z2662,Z2662⟩,⟨Z3351,Z7077,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,Z7335,(R u1 Z101 1)⟩,⟨Z1107,(R (R Z4798 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1893 101),Z5750,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2864,Z6730,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z450 65),Z3882,Z7464,(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z5978 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6859,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u46 Z680 46),Z4242,(R (R (R Z7597 u21 21) u85 85) u99 99),(R u46 Z680 46)⟩,⟨(R Z1498 u85 85),Z5100,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2493 57),(R (R Z6242 u21 21) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3260,Z6974,Z3260,Z3260⟩⟩,⟨⟨Z806,Z4662,(R Z7796 u99 99),Z806⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2696 u120 120),(R (R Z6420 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3441,(R (R Z7099 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z175,Z3753,Z7372,Z175⟩,⟨(R Z1145 u85 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5789 u42 42),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2880,(R Z6770 u99 99),Z2880,Z2880⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z3992 u8 8) u72 72),(R (R (R Z7496 u21 21) u82 82) u85 85),(R u74 Z510 74)⟩,⟨(R u27 Z1364 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2401,Z6041,Z2401,Z2401⟩,⟨Z3105,Z6897,Z3105,Z3105⟩⟩,⟨⟨(R Z721 u110 110),Z4320,(R (R Z7628 u21 21) u85 85),(R Z721 u110 110)⟩,⟨Z1514,Z5145,Z1514,Z1514⟩,⟨Z2568,(R (R Z6297 u21 21) u85 85),Z2568,Z2568⟩,⟨Z3277,Z7011,Z3277,Z3277⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4716 u120 120),Z7852,(R (R Z878 u82 82) u85 85)⟩,⟨Z1632,(R Z5470 u36 36),Z1632,Z1632⟩,⟨Z2755,Z6476,Z2755,Z2755⟩,⟨Z3536,Z7125,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3603,(R Z7293 u82 82),(R u65 Z20 65)⟩,⟨(R u91 Z982 91),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1657,(R Z5583 u120 120),Z1657,Z1657⟩,⟨Z2804,Z6617,Z2804,Z2804⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3823,(R Z7410 u82 82),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),(R Z5848 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),(R Z6801 u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4032 u8 8) u72 72),(R (R Z7538 u82 82) u99 99),(R u44 Z583 44)⟩,⟨(R u27 Z1396 27),Z5039,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2439 46),Z6091,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨(R u46 Z3178 46),(R Z6937 u99 99),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z760,Z4532,Z7680,Z760⟩,⟨Z1538,Z5190,Z1538,Z1538⟩,⟨(R Z2644 u99 99),(R (R (R Z6352 u21 21) u82 82) u85 85),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨(R Z3311 u120 120),(R Z7059 u99 99),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7318 u82 82),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z4785 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R Z5721 u42 42) u120 120),(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨Z2831,Z6715,Z2831,Z2831⟩⟩,⟨⟨Z326,Z3862,(R Z7435 u99 99),Z326⟩,⟨(R Z1227 u8 8),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2233 44),(R Z5918 u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),Z6826,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z647,Z4142,(R (R Z7573 u21 21) u85 85),Z647⟩,⟨(R u91 Z1429 91),Z5085,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,Z6138,Z2455,Z2455⟩,⟨Z3233,(R Z6958 u82 82),Z3233,Z3233⟩⟩,⟨⟨Z784,(R Z4614 u42 42),(R Z7771 u99 99),Z784⟩,⟨(R u27 Z1558 27),(R (R Z5378 u36 36) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2675,(R Z6394 u82 82),Z2675,Z2675⟩,⟨Z3372,(R (R (R Z7082 u21 21) u82 82) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,Z7341,(R u65 Z116 65)⟩,⟨Z1111,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1902 101),(R Z5761 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2868,(R (R Z6735 u21 21) u85 85),Z2868,Z2868⟩⟩,⟨⟨(R u74 Z492 74),Z3886,Z7479,(R u74 Z492 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2325 u110 110),Z5988,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u44 Z3066 44),Z6877,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u46 Z687 46),Z4254,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u46 Z687 46)⟩,⟨Z1502,Z5112,Z1502,Z1502⟩,⟨(R u121 Z2523 121),Z6252,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,Z6980,Z3265,Z3265⟩⟩,⟨⟨Z813,Z4672,Z7811,Z813⟩,⟨(R u91 Z1597 91),Z5431,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,(R (R Z6436 u21 21) u85 85),Z2700,Z2700⟩,⟨Z3465,(R (R Z7105 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z183,Z3763,Z7376,Z183⟩,⟨Z1158,(R (R Z4826 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1974 37),(R Z5802 u42 42),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2885,Z6776,Z2885,Z2885⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4002 u8 8) u72 72),(R (R (R Z7500 u21 21) u82 82) u85 85),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2411,(R Z6046 u82 82),Z2411,Z2411⟩,⟨(R u57 Z3118 57),Z6917,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z729,Z4348,(R (R Z7632 u21 21) u85 85),Z729⟩,⟨Z1518,(R (R Z5153 u36 36) u120 120),Z1518,Z1518⟩,⟨(R (R Z2590 u82 82) u98 98),Z6303,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3281,Z7015,Z3281,Z3281⟩⟩,⟨⟨Z901,Z4726,Z901,Z901⟩,⟨Z1640,(R Z5476 u42 42),Z1640,Z1640⟩,⟨Z2766,Z6486,Z2766,Z2766⟩,⟨Z3550,(R Z7140 u99 99),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z7299,(R u65 Z24 65)⟩,⟨Z1000,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1000,Z1000⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z5606,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨Z2808,Z6622,Z2808,Z2808⟩⟩,⟨⟨Z293,Z3829,(R (R Z7415 u21 21) u85 85),Z293⟩,⟨Z1202,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1202,Z1202⟩,⟨Z2112,Z5854,Z2112,Z2112⟩,⟨(R u121 Z2945 121),(R (R Z6806 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z596,(R (R Z4040 u8 8) u72 72),(R Z7544 u82 82),Z596⟩,⟨(R u27 Z1401 27),(R Z5053 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2443,Z6098,Z2443,Z2443⟩,⟨Z3195,Z6943,Z3195,Z3195⟩⟩,⟨⟨Z765,Z4544,Z7686,Z765⟩,⟨Z1542,(R Z5213 u42 42),Z1542,Z1542⟩,⟨Z2648,(R (R Z6366 u82 82) u99 99),Z2648,Z2648⟩,⟨(R Z3316 u120 120),Z7066,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3663,(R (R Z7324 u21 21) u85 85),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1035,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1880 37),(R Z5734 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6719,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3873,Z7442,(R (R Z349 u72 72) u103 103)⟩,⟨Z1238,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1238,Z1238⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5958,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z6837,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z668,Z4168,(R (R Z7577 u21 21) u85 85),Z668⟩,⟨(R Z1469 u21 21),Z5089,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2481,Z6157,Z2481,Z2481⟩,⟨Z3241,(R (R Z6963 u21 21) u85 85),Z3241,Z3241⟩⟩,⟨⟨Z796,Z4628,(R Z7787 u99 99),Z796⟩,⟨(R u27 Z1566 27),(R Z5388 u42 42),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2682,(R (R Z6402 u21 21) u85 85),Z2682,Z2682⟩,⟨Z3378,(R Z7087 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3742,Z7350,(R Z139 u99 99)⟩,⟨Z1115,(R (R Z4807 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1935 101),(R Z5774 u36 36),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2872,Z6740,Z2872,Z2872⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z3976 u8 8) u72 72),Z7483,(R u74 Z499 74)⟩,⟨Z1307,(R (R Z4887 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z6010,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,⟨Z3089,Z6886,Z3089,Z3089⟩⟩,⟨⟨Z700,(R Z4278 u42 42),(R (R Z7609 u21 21) u85 85),Z700⟩,⟨Z1506,Z5125,Z1506,Z1506⟩,⟨Z2541,Z6274,Z2541,Z2541⟩,⟨Z3269,Z6989,Z3269,Z3269⟩⟩,⟨⟨Z822,Z4684,Z7815,Z822⟩,⟨Z1615,(R Z5445 u42 42),Z1615,Z1615⟩,⟨(R u101 Z2729 101),(R (R Z6442 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3475,Z7110,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3786,Z7392,(R Z190 u72 72)⟩,⟨Z1173,(R (R Z4831 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5809 u42 42),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2929 57),Z6782,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4009 u8 8) u36 36) u72 72),(R Z7509 u82 82),(R u91 Z546 91)⟩,⟨(R u91 Z1383 91),Z4972,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,Z6054,Z2418,Z2418⟩,⟨(R u121 Z3138 121),Z6921,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z742,(R Z4406 u120 120),(R Z7652 u99 99),Z742⟩,⟨Z1524,(R Z5163 u42 42),Z1524,Z1524⟩,⟨Z2594,(R Z6316 u99 99),Z2594,Z2594⟩,⟨Z3288,Z7030,Z3288,Z3288⟩⟩,⟨⟨Z936,(R (R (R Z4742 u8 8) u42 42) u72 72),Z936,Z936⟩,⟨Z1644,Z5488,Z1644,Z1644⟩,⟨(R Z2776 u38 38),Z6514,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3568,(R Z7144 u99 99),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,Z7163,(R u1 Z5 1)⟩,⟨(R u91 Z967 91),(R (R Z4749 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,Z5540,Z1650,Z1650⟩,⟨Z2786,(R Z6588 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3810,(R Z7400 u82 82),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1183,(R (R Z4836 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R Z2058 u103 103) u120 120),(R Z5815 u42 42),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u121 Z2934 121),Z6791,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4018 u8 8) u72 72),(R Z7519 u82 82),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),(R Z5018 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2432 u103 103),Z6072,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3150 121),Z6929,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z752,Z4460,(R Z7659 u99 99),Z752⟩,⟨Z1530,Z5177,Z1530,Z1530⟩,⟨Z2616,Z6333,Z2616,Z2616⟩,⟨Z3296,Z7035,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7308 u82 82),(R u65 Z29 65)⟩,⟨Z1011,(R (R Z4769 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5676 u42 42) u120 120),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2817,Z6692,Z2817,Z2817⟩⟩,⟨⟨Z298,Z3839,(R (R Z7422 u21 21) u85 85),Z298⟩,⟨Z1212,(R (R Z4854 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z2175 44),(R Z5859 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2951 57),(R (R Z6814 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4050,(R Z7562 u82 82),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),(R Z5069 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R Z6113 u82 82),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨(R Z3207 u110 110),(R Z6948 u82 82),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z773,(R Z4572 u36 36),(R Z7702 u99 99),Z773⟩,⟨Z1547,(R Z5331 u42 42),Z1547,Z1547⟩,⟨Z2656,(R Z6384 u82 82),Z2656,Z2656⟩,⟨Z3327,Z7071,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R (R Z7331 u21 21) u85 85),Z88⟩,⟨(R Z1041 u82 82),(R (R (R Z4795 u8 8) u72 72) u120 120),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1890 101),(R Z5747 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2861,Z6727,Z2861,Z2861⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3879,(R Z7459 u99 99),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4871 u8 8) u42 42) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z5975 u82 82),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6854 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z674,Z4192,(R (R Z7585 u21 21) u85 85),Z674⟩,⟨(R Z1494 u85 85),Z5097,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2486 u108 108),(R Z6238 u82 82),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3257,(R (R Z6970 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R Z802 u8 8),Z4652,(R Z7793 u99 99),(R Z802 u8 8)⟩,⟨(R u91 Z1584 91),(R Z5404 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2693,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2693,Z2693⟩,⟨Z3386,(R (R Z7095 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3749,(R Z7367 u99 99),(R Z165 u36 36)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4813 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z5783 u36 36) u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2877,(R (R Z6766 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z3986 u8 8) u72 72),(R (R (R Z7490 u21 21) u82 82) u85 85),(R u74 Z507 74)⟩,⟨(R u74 Z1345 74),(R (R Z4892 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2388,Z6030,Z2388,Z2388⟩,⟨(R Z3101 u108 108),(R Z6892 u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z709 74),Z4304,(R (R Z7625 u21 21) u85 85),(R u74 Z709 74)⟩,⟨Z1511,Z5136,Z1511,Z1511⟩,⟨(R u34 Z2560 34),Z6283,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3274,(R Z7006 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R Z828 u72 72),Z4708,Z7849,(R Z828 u72 72)⟩,⟨Z1626,(R (R Z5464 u36 36) u42 42),Z1626,Z1626⟩,⟨(R Z2748 u85 85),(R Z6458 u99 99),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3510,(R Z7119 u99 99),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z7168,(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R (R Z4754 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,Z5569,Z1654,Z1654⟩,⟨(R Z2801 u120 120),(R Z6596 u99 99),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3816,(R Z7407 u82 82),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),(R (R Z4842 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R Z5839 u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2938 121),(R Z6795 u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z570,(R (R Z4026 u8 8) u72 72),(R (R Z7535 u82 82) u99 99),Z570⟩,⟨(R u91 Z1393 91),(R Z5028 u42 42),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6088,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3173,(R (R Z6933 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z757,Z4512,Z7665,Z757⟩,⟨Z1535,(R Z5187 u120 120),Z1535,Z1535⟩,⟨Z2627,Z6340,Z2627,Z2627⟩,⟨Z3303,(R (R Z7055 u21 21) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7315 u82 82),(R u65 Z33 65)⟩,⟨Z1015,(R (R Z4781 u8 8) u72 72),Z1015,Z1015⟩,⟨(R (R (R Z1865 u98 98) u99 99) u108 108),Z5700,(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108)⟩,⟨Z2827,Z6708,Z2827,Z2827⟩⟩,⟨⟨(R Z322 u8 8),Z3859,Z7430,(R Z322 u8 8)⟩,⟨Z1223,(R (R Z4858 u8 8) u72 72),Z1223,Z1223⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z5871 u120 120),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2974 121),(R Z6820 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z642,(R Z4108 u120 120),(R (R Z7567 u21 21) u85 85),Z642⟩,⟨(R u91 Z1426 91),(R Z5079 u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2452 44),(R (R Z6120 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3211,(R Z6955 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z778,(R Z4600 u42 42),Z7725,Z778⟩,⟨Z1552,(R Z5374 u36 36),Z1552,Z1552⟩,⟨Z2665,(R Z6390 u82 82),Z2665,Z2665⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3696,Z7338,(R u1 Z103 1)⟩,⟨Z1108,(R (R Z4799 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1898 101),(R (R Z5753 u36 36) u42 42),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2865,Z6732,Z2865,Z2865⟩⟩,⟨⟨(R u74 Z486 74),Z3883,Z7465,(R u74 Z486 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4875 u8 8) u42 42) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z5980 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6860,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u46 Z681 46),Z4244,(R (R (R Z7600 u21 21) u85 85) u99 99),(R u46 Z681 46)⟩,⟨(R Z1499 u85 85),Z5101,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2499 57),(R (R Z6244 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3262,Z6977,Z3262,Z3262⟩⟩,⟨⟨Z807,Z4664,Z7808,Z807⟩,⟨(R u91 Z1591 91),Z5410,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2697,(R (R Z6430 u21 21) u85 85),Z2697,Z2697⟩,⟨Z3443,(R (R Z7102 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z176,Z3754,Z7373,Z176⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4819 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1971 37),(R Z5793 u42 42),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2881,Z6771,Z2881,Z2881⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z3996 u8 8) u72 72),(R (R (R Z7497 u21 21) u82 82) u85 85),(R u74 Z511 74)⟩,⟨(R u27 Z1371 27),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2403,Z6042,Z2403,Z2403⟩,⟨(R u57 Z3106 57),Z6898,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z724,Z4322,(R (R Z7629 u21 21) u85 85),Z724⟩,⟨Z1515,Z5146,Z1515,Z1515⟩,⟨Z2578,(R (R Z6298 u21 21) u85 85),Z2578,Z2578⟩,⟨Z3278,Z7012,Z3278,Z3278⟩⟩,⟨⟨Z894,(R Z4718 u120 120),Z894,Z894⟩,⟨Z1634,(R Z5473 u42 42),Z1634,Z1634⟩,⟨Z2758,Z6478,Z2758,Z2758⟩,⟨Z3539,Z7126,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R Z7294 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z985,(R (R (R Z4759 u8 8) u42 42) u72 72),Z985,Z985⟩,⟨Z1658,Z5587,Z1658,Z1658⟩,⟨(R Z2805 u120 120),Z6618,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3824,(R (R Z7411 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1199,(R (R Z4846 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2100 121),(R Z5849 u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),(R Z6803 u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z7541 u82 82),(R u44 Z585 44)⟩,⟨(R u27 Z1398 27),Z5040,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2440 44),Z6092,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3180,Z6938,Z3180,Z3180⟩⟩,⟨⟨Z761,Z4536,Z7682,Z761⟩,⟨Z1539,Z5191,Z1539,Z1539⟩,⟨(R Z2645 u99 99),(R Z6354 u82 82),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨(R Z3312 u120 120),Z7060,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R (R Z7320 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z4786 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5723 u42 42),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2847,Z6716,Z2847,Z2847⟩⟩,⟨⟨Z343,Z3864,Z7439,Z343⟩,⟨Z1228,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1228,Z1228⟩,⟨(R u44 Z2242 44),Z5953,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2978 121),Z6827,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z648,(R Z4150 u36 36),(R (R Z7574 u21 21) u85 85),Z648⟩,⟨(R u91 Z1430 91),Z5086,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2469,Z6140,Z2469,Z2469⟩,⟨Z3234,(R (R Z6959 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z787,(R Z4616 u42 42),(R Z7773 u99 99),Z787⟩,⟨(R u27 Z1560 27),(R Z5379 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2676,(R Z6396 u82 82),Z2676,Z2676⟩,⟨Z3373,(R Z7083 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R Z7344 u99 99),(R u65 Z117 65)⟩,⟨Z1112,(R (R (R Z4804 u8 8) u42 42) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1903 101),(R Z5765 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2869,Z6736,Z2869,Z2869⟩⟩,⟨⟨(R u74 Z496 74),Z3888,Z7480,(R u74 Z496 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4881 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2339 46),(R Z5994 u99 99),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u44 Z3069 44),Z6880,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u46 Z691 46),Z4256,(R (R (R Z7604 u21 21) u85 85) u99 99),(R u46 Z691 46)⟩,⟨Z1503,Z5115,Z1503,Z1503⟩,⟨(R u121 Z2525 121),(R Z6257 u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3266,(R Z6983 u99 99),Z3266,Z3266⟩⟩,⟨⟨Z815,Z4673,Z7812,Z815⟩,⟨(R u91 Z1598 91),Z5432,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),(R (R Z6438 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3469,(R (R Z7106 u21 21) u85 85),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z187,Z3776,Z7388,Z187⟩,⟨Z1167,(R (R Z4827 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2011,(R (R Z5803 u42 42) u120 120),Z2011,Z2011⟩,⟨(R u57 Z2914 57),Z6777,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4004 u8 8) u72 72),(R (R Z7503 u82 82) u99 99),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2412,(R Z6048 u82 82),Z2412,Z2412⟩,⟨(R u121 Z3132 121),(R Z6918 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z733,(R Z4354 u120 120),(R Z7634 u99 99),Z733⟩,⟨Z1519,(R Z5155 u36 36),Z1519,Z1519⟩,⟨(R (R Z2591 u82 82) u98 98),Z6306,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3282,Z7027,Z3282,Z3282⟩⟩,⟨⟨Z906,(R (R Z4735 u8 8) u72 72),Z906,Z906⟩,⟨Z1641,(R Z5478 u42 42),Z1641,Z1641⟩,⟨Z2768,Z6490,Z2768,Z2768⟩,⟨Z3551,(R Z7141 u99 99),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7303,(R u65 Z25 65)⟩,⟨Z1001,(R (R Z4765 u8 8) u72 72),Z1001,Z1001⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R Z5615 u36 36),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨Z2810,Z6624,Z2810,Z2810⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R (R Z7418 u21 21) u85 85),(R Z294 u72 72)⟩,⟨Z1205,(R (R (R Z4850 u8 8) u42 42) u72 72),Z1205,Z1205⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5855,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z2946,(R (R Z6807 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4042 u8 8) u72 72),(R Z7545 u82 82),(R u74 Z602 74)⟩,⟨(R u27 Z1402 27),Z5055,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2444,Z6100,Z2444,Z2444⟩,⟨Z3197,Z6944,Z3197,Z3197⟩⟩,⟨⟨Z768,Z4548,Z7687,Z768⟩,⟨Z1543,(R (R Z5281 u42 42) u120 120),Z1543,Z1543⟩,⟨Z2649,(R (R Z6368 u82 82) u99 99),Z2649,Z2649⟩,⟨Z3317,Z7067,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3665,(R (R Z7327 u21 21) u85 85),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1036 u82 82),(R (R (R Z4790 u8 8) u42 42) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1881 37),Z5735,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6720,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3874,Z7443,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1248 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R (R Z2249 u36 36) u42 42) 44),Z5959,(R u44 (R (R Z2249 u36 36) u42 42) 44),(R u44 (R (R Z2249 u36 36) u42 42) 44)⟩,⟨(R u121 Z2982 121),(R Z6848 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z669,(R Z4174 u120 120),(R (R (R Z7579 u21 21) u85 85) u99 99),Z669⟩,⟨Z1470,Z5090,Z1470,Z1470⟩,⟨(R (R Z2482 u108 108) u110 110),Z6159,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3245,(R (R Z6966 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨(R Z798 u8 8),Z4632,(R Z7788 u99 99),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),(R Z5389 u42 42),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2683,(R (R Z6404 u21 21) u85 85),Z2683,Z2683⟩,⟨Z3380,(R Z7090 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3743,Z7351,Z141⟩,⟨Z1135,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1135,Z1135⟩,⟨(R u101 Z1941 101),(R (R Z5775 u36 36) u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2873,Z6743,Z2873,Z2873⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z3978 u8 8) u72 72),Z7485,(R u74 Z501 74)⟩,⟨(R Z1328 u10 10),(R (R Z4888 u8 8) u72 72),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6012,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3093,(R Z6887 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u74 Z702 74),Z4292,(R (R Z7610 u21 21) u85 85),(R u74 Z702 74)⟩,⟨Z1507,Z5127,Z1507,Z1507⟩,⟨(R u34 Z2553 34),Z6276,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3270,Z6990,Z3270,Z3270⟩⟩,⟨⟨(R Z824 u72 72),Z4688,Z7816,(R Z824 u72 72)⟩,⟨Z1620,Z5452,Z1620,Z1620⟩,⟨(R u101 Z2732 101),(R (R Z6444 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3491,Z7113,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z191,Z3787,Z7393,Z191⟩,⟨(R Z1174 u21 21),(R (R Z4832 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z5811 u42 42) u120 120),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),Z6785,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z7510 u82 82),(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),Z4984,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2424,Z6056,Z2424,Z2424⟩,⟨(R u121 Z3142 121),(R Z6923 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z744,Z4424,(R Z7655 u99 99),Z744⟩,⟨Z1526,Z5165,Z1526,Z1526⟩,⟨Z2600,Z6317,Z2600,Z2600⟩,⟨Z3290,Z7031,Z3290,Z3290⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4744 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,Z5489,Z1646,Z1646⟩,⟨(R Z2777 u38 38),(R Z6572 u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3570,Z7147,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,Z7164,(R u1 Z8 1)⟩,⟨(R u91 Z970 91),(R (R Z4751 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,Z5541,Z1651,Z1651⟩,⟨Z2788,(R Z6590 u99 99),Z2788,Z2788⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3811,(R (R Z7402 u82 82) u99 99),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1184,(R (R Z4837 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z2059 u72 72) u103 103),(R Z5816 u42 42),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u121 Z2935 121),Z6792,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4020 u8 8) u72 72),(R Z7520 u82 82),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),(R Z5021 u42 42),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2433 u103 103),Z6082,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3155,Z6930,Z3155,Z3155⟩⟩,⟨⟨Z753,Z4468,Z7662,Z753⟩,⟨Z1531,Z5178,Z1531,Z1531⟩,⟨Z2618,Z6335,Z2618,Z2618⟩,⟨Z3297,Z7036,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7309 u82 82),(R u65 Z30 65)⟩,⟨Z1012,(R (R Z4773 u8 8) u72 72),Z1012,Z1012⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5677 u42 42),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2819,Z6698,Z2819,Z2819⟩⟩,⟨⟨Z300,Z3841,(R Z7425 u99 99),Z300⟩,⟨Z1214,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1214,Z1214⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z5863 u120 120),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z6815 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,Z4080,(R Z7564 u82 82),Z618⟩,⟨(R u91 Z1423 91),Z5072,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2449 46),(R Z6115 u82 82),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨(R Z3208 u110 110),(R (R Z6950 u82 82) u99 99),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z774,(R Z4588 u36 36),(R Z7703 u99 99),Z774⟩,⟨Z1548,(R Z5354 u42 42),Z1548,Z1548⟩,⟨Z2658,(R Z6386 u82 82),Z2658,Z2658⟩,⟨Z3339,(R Z7073 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,Z7332,(R u1 Z89 1)⟩,⟨Z1095,(R (R Z4796 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1891 101),(R Z5748 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2862,Z6728,Z2862,Z2862⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3880,(R Z7460 u99 99),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2291 37),(R Z5976 u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6855 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u46 Z675 46),(R Z4238 u120 120),(R (R Z7586 u21 21) u85 85),(R u46 Z675 46)⟩,⟨(R Z1495 u85 85),(R Z5098 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2487 u108 108) u110 110),(R Z6240 u82 82),(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,⟨Z3258,Z6971,Z3258,Z3258⟩⟩,⟨⟨(R Z803 u8 8),(R Z4658 u120 120),(R Z7794 u99 99),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),Z5405,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2694 u120 120),(R (R Z6417 u21 21) u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3388,(R (R Z7096 u21 21) u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3750,(R Z7368 u99 99),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4814 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z5784 u36 36) u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2878,Z6767,Z2878,Z2878⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z3988 u8 8) u72 72),(R (R (R (R Z7492 u21 21) u82 82) u85 85) u99 99),(R u74 Z508 74)⟩,⟨(R u74 Z1352 74),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2389,Z6038,Z2389,Z2389⟩,⟨(R Z3102 u108 108),Z6893,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z711,Z4312,(R (R Z7626 u21 21) u85 85),Z711⟩,⟨Z1512,Z5141,Z1512,Z1512⟩,⟨(R u34 Z2561 34),(R Z6294 u82 82),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3275,(R Z7007 u99 99),Z3275,Z3275⟩⟩,⟨⟨(R Z829 u72 72),(R Z4710 u120 120),Z7850,(R Z829 u72 72)⟩,⟨Z1628,(R Z5467 u36 36),Z1628,Z1628⟩,⟨Z2753,(R Z6460 u99 99),Z2753,Z2753⟩,⟨Z3512,Z7123,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3596,Z7171,(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z979 91),(R (R Z4756 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1655,Z5570,Z1655,Z1655⟩,⟨(R Z2802 u120 120),Z6610,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3817,(R Z7408 u82 82),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1196 u85 85),(R (R Z4843 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2086 u33 33) u42 42),Z5840,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨(R u121 Z2939 121),(R (R Z6797 u82 82) u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4028 u8 8) u72 72),(R (R Z7536 u82 82) u99 99),(R u44 Z574 44)⟩,⟨Z1394,(R Z5032 u120 120),Z1394,Z1394⟩,⟨(R u46 Z2437 46),Z6089,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R u46 Z3174 46),Z6934,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z758,Z4524,Z7678,Z758⟩,⟨Z1536,(R Z5188 u120 120),Z1536,Z1536⟩,⟨(R Z2641 u99 99),Z6344,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3306,Z7056,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7316 u82 82),(R u65 Z34 65)⟩,⟨Z1021,(R (R Z4782 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R Z5713 u36 36) u120 120),(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R (R Z1866 u98 98) u99 99) u108 108)⟩,⟨Z2829,Z6712,Z2829,Z2829⟩⟩,⟨⟨(R Z323 u8 8),Z3860,Z7431,(R Z323 u8 8)⟩,⟨(R Z1224 u8 8),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2229 44),Z5872,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),Z6821,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z643,Z4122,(R (R (R Z7569 u21 21) u85 85) u99 99),Z643⟩,⟨(R u91 Z1427 91),Z5083,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2453 44),Z6126,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3219,(R Z6956 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z780,(R (R Z4608 u42 42) u120 120),Z7728,Z780⟩,⟨Z1553,(R Z5376 u36 36),Z1553,Z1553⟩,⟨(R Z2670 u36 36),(R Z6391 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3353,Z7079,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7339,(R u1 Z104 1)⟩,⟨Z1109,(R (R Z4801 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1899 101),(R (R Z5755 u36 36) u42 42),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2866,Z6733,Z2866,Z2866⟩⟩,⟨⟨(R u74 Z488 74),Z3884,Z7466,(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4876 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),Z5984,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6875,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z685,Z4246,(R (R (R Z7601 u21 21) u85 85) u99 99),Z685⟩,⟨Z1500,Z5108,Z1500,Z1500⟩,⟨(R u121 Z2516 121),Z6245,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z6978,Z3263,Z3263⟩⟩,⟨⟨Z809,Z4668,Z7809,Z809⟩,⟨(R u91 Z1592 91),Z5411,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2698 u120 120),(R (R Z6432 u21 21) u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3446,(R (R Z7103 u21 21) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z177,Z3756,Z7374,Z177⟩,⟨(R Z1147 u82 82),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1972 37),(R Z5796 u42 42),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2882,Z6774,Z2882,Z2882⟩⟩,⟨⟨Z512,(R (R Z3998 u8 8) u72 72),(R (R (R Z7498 u21 21) u82 82) u85 85),Z512⟩,⟨(R u27 Z1377 27),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,Z6043,Z2404,Z2404⟩,⟨(R u57 Z3110 57),Z6899,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z726,Z4328,(R (R Z7630 u21 21) u85 85),Z726⟩,⟨Z1516,(R Z5150 u36 36),Z1516,Z1516⟩,⟨(R Z2588 u98 98),(R (R Z6300 u21 21) u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3279,Z7013,Z3279,Z3279⟩⟩,⟨⟨Z896,(R Z4720 u120 120),Z896,Z896⟩,⟨Z1635,(R Z5474 u42 42),Z1635,Z1635⟩,⟨Z2762,Z6480,Z2762,Z2762⟩,⟨Z3546,Z7127,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7296,(R u65 Z22 65)⟩,⟨Z989,(R (R Z4761 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5588 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,Z6619,Z2806,Z2806⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3826,(R (R Z7412 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1200 u85 85),(R (R Z4847 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2106 121),Z5852,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),(R Z6804 u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z592 74),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z7542 u82 82),(R u74 Z592 74)⟩,⟨(R u27 Z1399 27),Z5041,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2441 44),Z6094,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3186,Z6941,Z3186,Z3186⟩⟩,⟨⟨Z763,(R Z4540 u120 120),Z7683,Z763⟩,⟨Z1540,Z5192,Z1540,Z1540⟩,⟨(R Z2646 u99 99),(R Z6358 u82 82),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨(R Z3314 u120 120),Z7064,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3651,(R (R Z7321 u21 21) u85 85),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1033,(R (R Z4787 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5724 u42 42),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2850,(R Z6717 u82 82),Z2850,Z2850⟩⟩,⟨⟨(R Z347 u72 72),Z3866,Z7440,(R Z347 u72 72)⟩,⟨Z1229,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z1229,Z1229⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),Z5955,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,⟨(R u121 Z2979 121),(R Z6830 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z665,(R Z4154 u42 42),(R (R Z7575 u21 21) u85 85),Z665⟩,⟨Z1446,Z5087,Z1446,Z1446⟩,⟨Z2470,Z6150,Z2470,Z2470⟩,⟨Z3239,(R (R Z6960 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z789,Z4621,(R Z7774 u99 99),Z789⟩,⟨(R u27 Z1564 27),(R Z5385 u42 42),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2677,(R Z6398 u82 82),Z2677,Z2677⟩,⟨Z3375,(R Z7084 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3727,Z7348,(R u65 Z125 65)⟩,⟨Z1113,(R (R Z4805 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5768 u36 36),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2870,Z6737,Z2870,Z2870⟩⟩,⟨⟨(R u74 Z497 74),Z3891,Z7481,(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2345 46),(R Z5996 u99 99),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u44 Z3072 44),Z6881,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u74 Z698 74),Z4258,(R (R Z7607 u21 21) u85 85),(R u74 Z698 74)⟩,⟨Z1504,Z5116,Z1504,Z1504⟩,⟨(R u121 Z2529 121),(R Z6258 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,Z6987,Z3267,Z3267⟩⟩,⟨⟨Z816,Z4676,Z7813,Z816⟩,⟨Z1603,Z5441,Z1603,Z1603⟩,⟨(R u37 Z2712 37),(R (R Z6440 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3470,Z7107,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3780,Z7389,(R Z188 u72 72)⟩,⟨Z1168,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1168,Z1168⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z5807 u42 42) u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u57 Z2915 57),(R Z6779 u82 82),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4006 u8 8) u72 72),(R Z7504 u82 82),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,(R (R Z6050 u21 21) u85 85),Z2414,Z2414⟩,⟨(R u121 Z3136 121),(R (R Z6919 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z737,(R Z4356 u120 120),Z7638,Z737⟩,⟨Z1520,(R (R Z5161 u42 42) u120 120),Z1520,Z1520⟩,⟨(R (R Z2592 u82 82) u98 98),Z6308,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3283,Z7028,Z3283,Z3283⟩⟩,⟨⟨Z907,(R (R Z4738 u8 8) u72 72),Z907,Z907⟩,⟨Z1642,(R Z5479 u42 42),Z1642,Z1642⟩,⟨Z2771,(R Z6497 u99 99),Z2771,Z2771⟩,⟨Z3564,(R Z7142 u99 99),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7304,(R u65 Z26 65)⟩,⟨Z1002,(R (R Z4766 u8 8) u72 72),Z1002,Z1002⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5661,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2811,Z6678,Z2811,Z2811⟩⟩,⟨⟨(R Z295 u72 72),Z3832,(R (R Z7419 u21 21) u85 85),(R Z295 u72 72)⟩,⟨Z1206,(R (R Z4851 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2170,Z5856,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4044 u8 8) u72 72),(R Z7557 u82 82),(R u74 Z603 74)⟩,⟨(R u27 Z1403 27),Z5056,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2445,Z6106,Z2445,Z2445⟩,⟨Z3199,Z6945,Z3199,Z3199⟩⟩,⟨⟨Z770,Z4550,(R Z7697 u99 99),Z770⟩,⟨Z1544,(R Z5283 u42 42),Z1544,Z1544⟩,⟨Z2651,(R Z6370 u82 82),Z2651,Z2651⟩,⟨Z3321,(R Z7068 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R (R Z7328 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R Z1037 u82 82),(R (R Z4792 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1885 37),Z5736,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6722 u99 99),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3875,(R Z7453 u99 99),(R Z352 u103 103)⟩,⟨(R Z1249 u120 120),(R (R (R Z4868 u8 8) u42 42) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2276,Z5966,Z2276,Z2276⟩,⟨Z2998,(R Z6851 u99 99),Z2998,Z2998⟩⟩,⟨⟨Z670,(R Z4176 u120 120),(R (R Z7580 u21 21) u85 85),Z670⟩,⟨(R Z1473 u21 21),Z5091,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2483 u108 108) u110 110),Z6162,(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨Z3246,(R (R Z6967 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨(R Z799 u8 8),(R Z4633 u120 120),(R Z7789 u99 99),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),Z5400,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2687,(R (R Z6406 u21 21) u85 85),Z2687,Z2687⟩,⟨Z3382,(R Z7091 u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3745,(R Z7362 u99 99),(R Z162 u8 8)⟩,⟨Z1136,(R (R Z4810 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R Z1957 u98 98) u110 110),(R Z5776 u36 36),(R (R Z1957 u98 98) u110 110),(R (R Z1957 u98 98) u110 110)⟩,⟨Z2874,Z6745,Z2874,Z2874⟩⟩,⟨⟨(R u74 Z503 74),(R (R Z3980 u8 8) u72 72),Z7486,(R u74 Z503 74)⟩,⟨Z1329,(R (R Z4889 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z6018,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,⟨Z3096,(R (R Z6888 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u74 Z703 74),Z4296,(R (R Z7611 u21 21) u85 85),(R u74 Z703 74)⟩,⟨Z1508,(R Z5128 u36 36),Z1508,Z1508⟩,⟨Z2554,Z6280,Z2554,Z2554⟩,⟨Z3271,(R Z7001 u99 99),Z3271,Z3271⟩⟩,⟨⟨(R Z825 u72 72),Z4692,Z7843,(R Z825 u72 72)⟩,⟨Z1621,(R Z5460 u120 120),Z1621,Z1621⟩,⟨(R u101 Z2734 101),(R (R Z6446 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3495,Z7114,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3789,Z7395,(R Z192 u72 72)⟩,⟨Z1180,(R (R Z4833 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z5812 u42 42) u120 120),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u121 Z2931 121),Z6788,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7513 u82 82) u99 99),(R u91 Z550 91)⟩,⟨(R u91 Z1385 91),Z5005,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,Z6060,Z2427,Z2427⟩,⟨(R u121 Z3143 121),Z6924,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z747,Z4428,(R Z7656 u99 99),Z747⟩,⟨Z1527,Z5171,Z1527,Z1527⟩,⟨Z2601,Z6318,Z2601,Z2601⟩,⟨Z3291,Z7032,Z3291,Z3291⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4745 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,Z5493,Z1647,Z1647⟩,⟨(R Z2778 u38 38),(R Z6581 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3572,Z7148,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37751 ok37751)
