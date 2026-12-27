import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s24157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423181868) (lf 57349) (lf 57349)) (node (lf 3288702989) (lf 9445453616455050592264) (lf 3288702989) (lf 3288702989)) (node (lf 122609976631447) (lf 9445624763136495632410) (lf 122609976631447) (lf 122609976631447)) (lf 139105067180221)) (node (node (lf 147336437276676) (lf 900806797361922076) (lf 147336437276676) (lf 147336437276676)) (node (lf 1532083) (lf 6051252709085342334988) (lf 1532083) (lf 1532083)) (node (lf 140202833862815) (lf 8781713118765142343716) (lf 140202833862815) (lf 140202833862815)) (lf 3227907)) (node (node (lf 33537319477275) (lf 16577003528) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557187741) (lf 990876586591076366) (lf 106115557187741) (lf 106115557187741)) (lf 1108016365720846534) (lf 3211601)) (node (node (lf 8265006124671624773784) (lf 1112519960582537248) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15302557896) (lf 140748226822176) (lf 15302557896) (lf 15302557896)) (lf 7315529777) (lf 963856091493089308))) (node (node (node (lf 1335431) (lf 16644636792) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 8191246156226359771144) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120967193) (lf 8707601881097975398432) (lf 8120967193) (lf 8120967193)) (lf 9335178535360133824700)) (node (node (lf 1812127763) (lf 1117002670025932840) (lf 1812127763) (lf 1812127763)) (node (lf 1515671) (lf 9445471633052583362572) (lf 1515671) (lf 1515671)) (node (lf 53332689952801) (lf 8117504250012521594950) (lf 53332689952801) (lf 53332689952801)) (lf 3260687)) (node (node (lf 121506840682637) (lf 806234502648332300) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 1153011673150554126) (lf 4362592315) (lf 4362592315)) (lf 876643) (lf 3178861)) (node (node (lf 95119098552453) (lf 1153035865829670992) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575462789254) (lf 108864268189756) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9224480056518695862450) (lf 864785690951942188))) (node (node (node (lf 1006706695) (lf 6862900447727854010392) (lf 1006706695) (lf 1006706695)) (node (lf 3288719399) (lf 9395355660) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675162) (lf 8191345248612301635616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9408965512754617893054)) (node (node (lf 14429642887) (lf 9150539918246993887276) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 8117504218126684389388) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490593) (lf 9445732879214366670928) (lf 141302345490593) (lf 141302345490593)) (lf 3309861)) (node (node (lf 88521357615255) (lf 129749620252686) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 999913472794427406) (lf 17114325151) (lf 17114325151)) (lf 139104127639725) (lf 3383707)) (node (node (lf 15503581351) (lf 9445363544462503018504) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 130855843250256) (lf 5436465223) (lf 5436465223)) (lf 2089207) (lf 94568200896536))) (node (node (node (lf 1188972292462395396) (lf 7896044216647034552344) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719405) (lf 108861046964236) (lf 3288719405) (lf 3288719405)) (node (lf 139103322218653) (lf 7674737337554715590692) (lf 139103322218653) (lf 139103322218653)) (lf 8657838145)) (node (node (lf 50031738707987) (lf 1144031966519083094) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004373065261234) (lf 11006148622) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1053968771944571042) (lf 3350935)) (node (node (lf 53330676293663) (lf 16577593424) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197728433) (lf 103364428267546) (lf 141300197728433) (lf 141300197728433)) (lf 131407344877742) (lf 15033172035)) (node (node (lf 828759099802173604) (lf 122054918258696) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6107619411) (lf 8707583863400931000346) (lf 6107619411) (lf 6107619411)) (lf 17114816747) (lf 117658213859356)))) (node (node (node (node (lf 286727) (lf 138550545711156) (lf 286727) (lf 286727)) (node (lf 7315234853) (lf 7674584199774221926408) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553951382) (lf 8781587012478017601562) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224719037)) (node (node (lf 774704907278172292) (lf 8265006121918684200988) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325524299813) (lf 7674566187574735667212) (lf 64325524299813) (lf 64325524299813)) (node (lf 1008928926708973726) (lf 7674737344151785357360) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227913)) (node (node (lf 51131384569883) (lf 936847137911209992) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021021) (lf 846764694902669326) (lf 139100906021021) (lf 139100906021021)) (lf 843877) (lf 3277145)) (node (node (lf 303139) (lf 990890335318802468) (lf 303139) (lf 303139)) (node (lf 15302557828) (lf 120957285662756) (lf 15302557828) (lf 15302557828)) (lf 8657707057) (lf 783713205909569566))) (node (node (node (lf 729663413244969092) (lf 138553498501216) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 103915728511117) (lf 8191291192222633558024) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376104027) (lf 7674638256163890004000) (lf 6376104027) (lf 6376104027)) (lf 115457138711704186634747966)) (node (node (lf 14161207443) (lf 8265096200508301541416) (lf 14161207443) (lf 14161207443)) (node (lf 1466519) (lf 8707655913298387664908) (lf 1466519) (lf 1466519)) (node (lf 70925010313297) (lf 8191345269503022563398) (lf 70925010313297) (lf 70925010313297)) (lf 3162395)) (node (node (lf 990879889489084556) (lf 990890333708189708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228243487) (lf 999895880608120846) (lf 4228243487) (lf 4228243487)) (lf 16846266603) (lf 3342701)) (node (node (lf 6641602578041397330052) (lf 1112519964743286878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455614601) (lf 129754989428796) (lf 114912455614601) (lf 114912455614601)) (lf 16712114389) (lf 1008908580441292858))) (node (node (node (lf 1543626759) (lf 7895918115857467949080) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 846753699786244108) (lf 61026184060943) (lf 61026184060943)) (node (lf 105181121531399715726983196) (lf 8707863089876363362336) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 70927023841345)) (node (node (lf 2214797321) (lf 9298167918430513791028) (lf 2214797321) (lf 2214797321)) (node (lf 12953526441) (lf 8191345237617185357836) (lf 12953526441) (lf 12953526441)) (node (lf 141302345375905) (lf 8781713149551467921500) (lf 141302345375905) (lf 141302345375905)) (lf 3244331)) (node (node (lf 122608365609119) (lf 140749501890574) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567473) (lf 1062970465587003406) (lf 70922862567473) (lf 70922862567473)) (lf 138554371817644) (lf 10470121500)) (node (node (lf 26940786647049) (lf 891787497707782152) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 130856648556636) (lf 6375989319) (lf 6375989319)) (lf 1056889) (lf 13423018008))) (node (node (node (lf 110511187370119) (lf 1008916277895102488) (lf 110511187370119) (lf 110511187370119)) (node (lf 11215908654132681343016) (lf 129751768203276) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1135030266232520860) (lf 9445624768634053771300) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304358772929)) (node (node (lf 10404369013426366930962) (lf 1135043458961997944) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 13959299086) (lf 35738222026805) (lf 35738222026805)) (lf 130307497681061) (lf 3162439)) (node (node (lf 10625612834976808796184) (lf 14899634270) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197630113) (lf 129752707727386) (lf 141300197630113) (lf 141300197630113)) (lf 909421) (lf 16912572540)) (node (node (lf 828759099802157192) (lf 6493947543058389352456) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14698602707) (lf 8191093043734633545754) (lf 14698602707) (lf 14698602707)) (lf 16846119099) (lf 94568603549726)))) (node (node (node (node (lf 548899) (lf 117660629778496) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 7305703361494888349704) (lf 33538393350181) (lf 33538393350181)) (node (lf 8120885333) (lf 9445723842328297963546) (lf 8120885333) (lf 8120885333)) (lf 139104664527069)) (node (node (lf 774704907278172292) (lf 9150611967044938924060) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 8781370831999322030092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338141) (lf 8117504237917893689392) (lf 6510338141) (lf 6510338141)) (lf 3195149)) (node (node (lf 51131384569869) (lf 1062947927477813256) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1062937480237678606) (lf 139101174472861) (lf 139101174472861)) (lf 991333) (lf 3277149)) (node (node (lf 1351717) (lf 1153019921904435236) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 103365904662576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007267) (lf 1008893187278503966))) (node (node (node (lf 2483134469) (lf 139654889193596) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 8707854069482969071624) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832853203) (lf 8117414157129253093408) (lf 14832853203) (lf 14832853203)) (lf 141304358887647)) (node (node (lf 10268893331) (lf 8412724196293774934056) (lf 10268893331) (lf 10268893331)) (node (lf 1368215) (lf 8117414146134136815628) (lf 1368215) (lf 1368215)) (node (lf 6510223393) (lf 8707863110767084290118) (lf 6510223393) (lf 6510223393)) (lf 3326235)) (node (node (lf 990895282853224588) (lf 1466382) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953575599) (lf 1071960072789655566) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 6051162634893771505672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876623) (lf 120959567364166) (lf 876623) (lf 876623)) (lf 16980549813) (lf 1135012668542779456))) (node (node (node (lf 11208302727) (lf 900814493674995736) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 1062926485121253388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709890978005) (lf 9445804910420125663264) (lf 123709890978005) (lf 123709890978005)) (lf 8658083905)) (node (node (lf 87971199107208) (lf 9150593972437638709312) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622825) (lf 8707863078881247084556) (lf 16711622825) (lf 16711622825)) (lf 1153045214564843680) (lf 3178801)) (node (node (lf 999903581619609750) (lf 11811577904) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 96718788228421268288241712) (lf 1071978764487606286) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8523735147) (lf 11543863340)) (node (node (lf 3288670217) (lf 84671522357256) (lf 3288670217) (lf 3288670217)) (node (lf 7449731087) (lf 140752387571806) (lf 7449731087) (lf 7449731087)) (lf 136905708437688) (lf 138548666662936))) (node (node (node (lf 900803497552822404) (lf 1144024266716463128) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318457409704) (lf 6493947545257412608012) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332690001951) (lf 8781587017975575740452) (lf 53332690001951) (lf 53332690001951)) (lf 141303956119745)) (node (node (lf 120407194820755) (lf 9150593984532266614870) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860085) (lf 15972810766) (lf 68723570860085) (lf 68723570860085)) (lf 15906676901) (lf 3342663)) (node (node (lf 10625756967207516209176) (lf 16577839214) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602264933595480224) (lf 96767761055776) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 909393) (lf 783709907374686232)) (node (node (lf 7181131821) (lf 8191047997842755108872) (lf 7181131821) (lf 7181131821)) (node (lf 1744981) (lf 8117360110635189665818) (lf 1744981) (lf 1744981)) (lf 70926889492541) (lf 136350046027806)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 8707655911099364409352) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120885273) (lf 7305649331493499338784) (lf 8120885273) (lf 8120885273)) (lf 9445872513900345131228)) (node (node (lf 1216014783430647814) (lf 9150422822457658785832) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 93696104730989123072213014) (lf 7674584201973245181964) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510338129) (lf 8707854091473201627184) (lf 6510338129) (lf 6510338129)) (lf 3326221)) (node (node (lf 103914386186381) (lf 98415686041612) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 846766893925957646) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7449976939) (lf 3244383)) (node (node (lf 95119098552483) (lf 1112503470458011718) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044231) (lf 122057602613296) (lf 127008023044231) (lf 127008023044231)) (lf 2056403) (lf 774711504212951080))) (node (node (node (lf 11074117765) (lf 900805697581842456) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965025444) (lf 9445732839631948070920) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16846151899) (lf 8191246169420499304480) (lf 16846151899) (lf 16846151899)) (lf 9445881521099734106334)) (node (node (lf 10671546515) (lf 9150620980841263448104) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 8191246158425383026700) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490653) (lf 8191345275000580702288) (lf 141302345490653) (lf 141302345490653)) (lf 3326241)) (node (node (lf 18144022421519) (lf 103366105989134) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325087) (lf 1062958370958917646) (lf 12819325087) (lf 12819325087)) (lf 8389500973) (lf 3375485)) (node (node (lf 11342766215) (lf 8117197971152999383048) (lf 11342766215) (lf 11342766215)) (node (lf 1486246157188972610) (lf 140750776959046) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1040503) (lf 1135043454868357240))) (node (node (node (lf 891803995751907463) (lf 9297933715856727310360) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 130853696299174) (lf 87970325725196) (lf 130853696299174) (lf 130853696299174)) (node (lf 121510733455517) (lf 8191147092427720228900) (lf 121510733455517) (lf 121510733455517)) (lf 8658067521)) (node (node (lf 101165808427144) (lf 9372062987713613070400) (lf 101165808427144) (lf 101165808427144)) (node (lf 94905178124558541550665754) (lf 9445795892225754628108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369789603) (lf 3391803)) (node (node (lf 35736342749213) (lf 12617932860) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744817) (lf 1153052355081388046) (lf 141300197744817) (lf 141300197744817)) (lf 110621361574202983892762670) (lf 12886040640)) (node (node (lf 101716705222821) (lf 103363220307976) (lf 101716705222821) (lf 101716705222821)) (node (lf 15034097864) (lf 6936696432321592819738) (lf 15034097864) (lf 15034097864)) (lf 17114833147) (lf 98966515908636))) (node (node (node (lf 900812294652502148) (lf 8265105198911463276568) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 483379) (lf 8117261023746805940236) (lf 483379) (lf 483379)) (node (lf 123710025195735) (lf 8781641061171104284708) (lf 123710025195735) (lf 123710025195735)) (lf 1157564758855778496)) (node (node (lf 8043618171440365453450) (lf 1112466082901360648) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 792718200033984526) (lf 68723839311917) (lf 68723839311917)) (lf 7449927751) (lf 3260747)) (node (node (lf 123705863938201) (lf 990890334647713818) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369674953) (lf 120957017227296) (lf 15369674953) (lf 15369674953)) (lf 893009) (lf 711654512359882780)) (node (node (lf 1342130966965354530) (lf 7674566185375712411656) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 134155184283858) (lf 8117414153830718210074) (lf 134155184283858) (lf 134155184283858)) (lf 114852675792889672658288700) (lf 13423149096))))) (node (node (node (node (node (lf 155653) (lf 13423198254) (lf 155653) (lf 155653)) (node (lf 7315267629) (lf 6493992579054663139336) (lf 7315267629) (lf 7315267629)) (node (lf 118211661586583) (lf 8117504225823265783834) (lf 118211661586583) (lf 118211661586583)) (lf 139105067049149)) (node (node (lf 147337511018500) (lf 900812294920142876) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466531) (lf 6493974566855176880140) (lf 1466531) (lf 1466531)) (node (lf 140202699612319) (lf 9445795905419894161444) (lf 140202699612319) (lf 140202699612319)) (lf 3318163)) (node (node (lf 51129505521691) (lf 806229004821676040) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472891) (lf 999883785980035086) (lf 139101174472891) (lf 139101174472891)) (lf 1108016365720846502) (lf 3244369)) (node (node (lf 1008911880453079196) (lf 806241101328810020) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14228717700) (lf 96768029491236) (lf 14228717700) (lf 14228717700)) (lf 1056849) (lf 1116978478823964700))) (node (node (node (lf 1204363) (lf 123159664394326) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 8707754990291166740488) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549304248956272664) (lf 8781388857392947822624) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445872510601273245884)) (node (node (lf 5570256915) (lf 1135017068535447592) (lf 5570256915) (lf 5570256915)) (node (lf 2023609) (lf 7305703363693911605260) (lf 2023609) (lf 2023609)) (node (lf 6510321745) (lf 8191291226307494019142) (lf 6510321745) (lf 6510321745)) (lf 3293455)) (node (node (lf 121508719763613) (lf 1112485874379390988) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592303) (lf 891809487940616206) (lf 4362592303) (lf 4362592303)) (lf 1007723) (lf 3195245)) (node (node (lf 125905692598437) (lf 999920075568562268) (lf 125905692598437) (lf 125905692598437)) (node (lf 126458200121478) (lf 114361826410556) (lf 126458200121478) (lf 126458200121478)) (lf 8389599349) (lf 1035922481624170540))) (node (node (node (lf 1543577607) (lf 7084261376612771282968) (lf 1543577607) (lf 1543577607)) (node (lf 4228259887) (lf 693631310173945868) (lf 4228259887) (lf 4228259887)) (node (lf 1810525) (lf 8707854082677108604960) (lf 1810525) (lf 1810525)) (lf 2105473)) (node (node (lf 7895918115861830975622) (lf 9150593961442522431532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 8707800028486463782924) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474257) (lf 8781713142954398154832) (lf 141302345474257) (lf 141302345474257)) (lf 3326245)) (node (node (lf 105014166282395) (lf 129750358917134) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 1062963868517138446) (lf 1581121) (lf 1581121)) (lf 139104127590573) (lf 3408255)) (node (node (lf 8486285992611741450374) (lf 9126920200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 140751448047696) (lf 6376005711) (lf 6376005711)) (lf 2023655) (lf 95667712540696))) (node (node (node (lf 9740061028098481635332) (lf 9150422813661565763608) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719401) (lf 114358605185036) (lf 3288719401) (lf 3288719401)) (node (lf 139103053717661) (lf 8117459195324550135844) (lf 139103053717661) (lf 139103053717661)) (lf 141304359002361)) (node (node (lf 10404224882845128286226) (lf 1117015866312949856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 11811553294) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1876069) (lf 3375425)) (node (node (lf 35736342732825) (lf 14764703795) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197728417) (lf 114359544709146) (lf 141300197728417) (lf 141300197728417)) (lf 139654017663150) (lf 15301959780)) (node (node (lf 792726454291169416) (lf 129751499767816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 6493992588950267789338) (lf 14430150867) (lf 14430150867)) (lf 17114816731) (lf 125354795368476)))) (node (node (node (node (lf 548871) (lf 105565599039546) (lf 548871) (lf 548871)) (node (lf 4094009357) (lf 8117306057544056471560) (lf 4094009357) (lf 4094009357)) (node (lf 1108003719927611542) (lf 9445669799132769419290) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224653533)) (node (node (lf 85771370446980) (lf 1035937875927810076) (lf 85771370446980) (lf 85771370446980)) (node (lf 103916265447589) (lf 8117288045344570212364) (lf 103916265447589) (lf 103916265447589)) (node (lf 1144037465621479582) (lf 8117459201921619902512) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3260681)) (node (node (lf 33537319477261) (lf 936823497270362120) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472885) (lf 891800691847462926) (lf 139101174472885) (lf 139101174472885)) (lf 991335) (lf 3178845)) (node (node (lf 11208532131) (lf 999897534573559844) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 122056797306916) (lf 1630279) (lf 1630279)) (lf 111830139851395718072385586) (lf 837756401438113822))) (node (node (node (lf 1089541) (lf 136354743648356) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 8707800026287440527368) (lf 130304812916909) (lf 130304812916909)) (node (lf 6241869851) (lf 8191147090228696973344) (lf 6241869851) (lf 6241869851)) (lf 115457138711704186634616894)) (node (node (lf 14161240211) (lf 9150539916047970631720) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 8781442889593360089100) (lf 1564839) (lf 1564839)) (node (lf 53332555735073) (lf 8707854103567829532742) (lf 53332555735073) (lf 53332555735073)) (lf 3195163)) (node (node (lf 990895282853224602) (lf 999897532962947084) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341871) (lf 1062946276330831886) (lf 8523341871) (lf 8523341871)) (lf 16040943843) (lf 3285391)) (node (node (lf 8412526040113757855906) (lf 630578715562180616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399305) (lf 130854501072956) (lf 14027399305) (lf 14027399305)) (lf 16712114357) (lf 1116994971498381370))) (node (node (node (lf 2617368583) (lf 8264852997332330070040) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 891789696731037708) (lf 3154436111) (lf 3154436111)) (node (lf 12839492374438441861148) (lf 9445732852826087604256) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658083961)) (node (node (lf 3825410057) (lf 8265006138411358617658) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 8707854071681992327180) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564942032) (lf 9445795936206219739228) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309867)) (node (node (lf 855771900802187414) (lf 12013748250) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 70922862567457) (lf 1071977664975962126) (lf 70922862567457) (lf 70922862567457)) (lf 1135037413930598572) (lf 10604339230)) (node (node (lf 3288670245) (lf 936823494652575752) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 140752253354076) (lf 7449731143) (lf 7449731143)) (lf 140754200477940) (lf 123155503644696))) (node (node (node (lf 110512261111943) (lf 1026930676404617240) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751783085) (lf 130851279847436) (lf 106114751783085) (lf 106114751783085)) (node (lf 1135028616763703452) (lf 8117504231320823922724) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224751841)) (node (node (lf 10404369013426501148690) (lf 8265105231896812109908) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 14764703758) (lf 35738222026797) (lf 35738222026797)) (lf 15369789605) (lf 3211591)) (node (node (lf 10625756950164884652056) (lf 15839158380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7121298999747529801888) (lf 130852219371546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7449976913) (lf 17046790270)) (node (node (lf 3154485283) (lf 7305604282303086018568) (lf 3154485283) (lf 3154485283)) (node (lf 14430134419) (lf 9445471640749164757018) (lf 14430134419) (lf 14430134419)) (lf 9372081034554964132026) (lf 102265185058846)))) (node (node (node (node (lf 9518817198302440767492) (lf 123158187999296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26941055082509) (lf 7674638242969750470664) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167513) (lf 8707863086577828479002) (lf 5839167513) (lf 5839167513)) (lf 139104664527037)) (node (node (lf 25840603750407) (lf 6862963501421172195358) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098981675520925874) (lf 6493992581253686394892) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332690051153) (lf 8191291214212866113584) (lf 53332690051153) (lf 53332690051153)) (lf 3244301)) (node (node (lf 88521223397517) (lf 1112519958971924488) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905906333) (lf 1071944679626637326) (lf 139100905906333) (lf 139100905906333)) (lf 827433) (lf 3342685)) (node (node (lf 88253503491431971867082756) (lf 1112497971423395888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 108863462883376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007251) (lf 1116979578335592478))) (node (node (node (lf 9463472261) (lf 5829873772398985314328) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 8781641045777941495816) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846135515) (lf 8191201133424225517600) (lf 16846135515) (lf 16846135515)) (lf 141304358887615)) (node (node (lf 10671562903) (lf 9150593959243499175976) (lf 10671562903) (lf 10671562903)) (node (lf 2023591) (lf 8781496932788888633356) (lf 2023591) (lf 2023591)) (node (lf 8657838113) (lf 8781650087062056714310) (lf 8657838113) (lf 8657838113)) (lf 3178785)) (node (node (lf 1302559) (lf 2023438) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 936857579513495566) (lf 12953575583) (lf 12953575583)) (lf 8389501035) (lf 3449251)) (node (node (lf 8412526040113757855876) (lf 6493884492663606050824) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745539) (lf 122059079008326) (lf 745539) (lf 745539)) (lf 16443547861) (lf 123158725222496))) (node (node (node (lf 13355786375) (lf 7822194189957278826520) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 1071933684510212108) (lf 131403519221927) (lf 131403519221927)) (node (lf 139103322218715) (lf 7305703376888051138596) (lf 139103322218715) (lf 139103322218715)) (lf 70927023611969)) (node (node (lf 101165808427158) (lf 9298167925027583557696) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622809) (lf 8781650055176219508748) (lf 16711622809) (lf 16711622809)) (lf 1153045214430625952) (lf 3359031)) (node (node (lf 999903581552459926) (lf 12013928496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96718788228421268288241696) (lf 1153043558988234766) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8523735143) (lf 11678081070)) (node (node (lf 97318121824421) (lf 87970057289736) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 130857722298476) (lf 1712209) (lf 1712209)) (lf 140754200477880) (lf 86871887822876))) (node (node (node (lf 900812293645844612) (lf 7896161310237346398232) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105564995961004) (lf 6936669403027247153164) (lf 105564995961004) (lf 105564995961004)) (node (lf 105785658228184424664186958) (lf 9445669804630327558180) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1157564759124410592)) (node (node (lf 6862900449933387776138) (lf 9372063005305799114848) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860061) (lf 17180917774) (lf 68723570860061) (lf 68723570860061)) (lf 16443547813) (lf 3162443)) (node (node (lf 88521357631641) (lf 806234503587856410) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602264933327044768) (lf 103364830920736) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 909361) (lf 864774700667502616)) (node (node (lf 1342104577880981538) (lf 8707556831907562078216) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6241820755) (lf 8191147086930162090010) (lf 6241820755) (lf 6241820755)) (lf 70926889361469) (lf 94569274638376)))) (node (node (node (node (lf 1335429) (lf 14362935382) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 7305757404690416893960) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120967253) (lf 7674584212968361459744) (lf 8120967253) (lf 8120967253)) (lf 9445872513900345131196)) (node (node (lf 1216014783430770703) (lf 1008916278968844328) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515699) (lf 8191093036038052151308) (lf 1515699) (lf 1515699)) (node (lf 8657838175) (lf 8781641067768174051376) (lf 8657838175) (lf 8657838175)) (lf 3162383)) (node (node (lf 121506572230797) (lf 12013633548) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 891802890870751246) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8255283307) (lf 3277151)) (node (node (lf 125905424130211) (lf 990900781685899334) (lf 125905424130211) (lf 125905424130211)) (node (lf 126458200129735) (lf 129754184122416) (lf 126458200129735) (lf 126458200129735)) (lf 1859795) (lf 783718703467708456))) (node (node (node (lf 1155205) (lf 8264843990133075312664) (lf 1155205) (lf 1155205)) (node (lf 1062952877965025420) (lf 8781713103371979554824) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14967070875) (lf 8707755003485306273824) (lf 14967070875) (lf 14967070875)) (lf 9445881521099734106302)) (node (node (lf 14429642899) (lf 954873083708735532) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 8707754992490189996044) (lf 4362543129) (lf 4362543129)) (node (lf 123710025212065) (lf 8707854109065387671632) (lf 123710025212065) (lf 123710025212065)) (lf 3178789)) (node (node (lf 34636831121423) (lf 135802974158862) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325179) (lf 1071965570347876366) (lf 17114325179) (lf 17114325179)) (lf 13429788191944845590572) (lf 3416479)) (node (node (lf 15503532199) (lf 8190984947447971807240) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 120960238452816) (lf 1925339) (lf 1925339)) (lf 974951) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 7084333434206809341976) (lf 1122313) (lf 1122313)) (node (lf 130854635831471) (lf 90169349013516) (lf 130854635831471) (lf 130854635831471)) (node (lf 139103053766813) (lf 7305757420083579682852) (lf 139103053766813) (lf 139103053766813)) (lf 8658034785)) (node (node (lf 1269787) (lf 1008923977697722454) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 9445804899425009385484) (lf 105016045559963) (lf 105016045559963)) (lf 15772475619) (lf 3178813)) (node (node (lf 53328528793629) (lf 13959299123) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744801) (lf 87971265249306) (lf 141300197744801) (lf 141300197744801)) (lf 140203773485287) (lf 1638539)) (node (node (lf 97318121808009) (lf 108860778528776) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712328) (lf 7674566195271317061658) (lf 1712328) (lf 1712328)) (lf 16980599019) (lf 102265050841116))) (node (node (node (lf 1155211) (lf 9150548914451132366872) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 8191048000041778364428) (lf 417827) (lf 417827)) (node (lf 140202833862875) (lf 9445723847825856102436) (lf 140202833862875) (lf 140202833862875)) (lf 1157563659344150720)) (node (node (lf 8043618172539877081226) (lf 98415417606152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95509714830349899919622172) (lf 846761396367736846) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 131407143526599) (lf 3293515)) (node (node (lf 123708011454621) (lf 999897533902471194) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295834757) (lf 122056528871456) (lf 14295834757) (lf 14295834757)) (lf 892977) (lf 864776899690758172)) (node (node (lf 1417261) (lf 8117288043145546956808) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 7674737332057157451802) (lf 1761367) (lf 1761367)) (lf 141304224768237) (lf 125355600674856))))) (node (node (node (node (node (lf 286725) (lf 102266661453876) (lf 286725) (lf 286725)) (node (lf 4094009381) (lf 6936714436824497684488) (lf 4094009381) (lf 4094009381)) (node (lf 122609976533143) (lf 8191291202118238208026) (lf 122609976533143) (lf 122609976533143)) (lf 141304224719085)) (node (node (lf 147337511141389) (lf 8412471988117571960860) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466515) (lf 6936696424625011425292) (lf 1466515) (lf 1466515)) (node (lf 140202699579551) (lf 9445804912619148918820) (lf 140202699579551) (lf 140202699579551)) (lf 3178761)) (node (node (lf 33537051025421) (lf 846775145363636232) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 1153006175592333326) (lf 103916399599773) (lf 103916399599773)) (lf 1108012517094375590) (lf 3260753)) (node (node (lf 1008911880453079192) (lf 891811143516471332) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15302459524) (lf 108862657576996) (lf 15302459524) (lf 15302459524)) (lf 1056817) (lf 1134992877333479452))) (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 9445624753240890982408) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549304248956256280) (lf 9445471644047699640352) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2089087)) (node (node (lf 10109185075051814371347) (lf 1144024267790204968) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564851) (lf 8117360102938608271372) (lf 1564851) (lf 1564851)) (node (lf 8657838173) (lf 8707800060372300988486) (lf 8657838173) (lf 8657838173)) (lf 3326223)) (node (node (lf 121508719730829) (lf 846775145632071692) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592287) (lf 936845484885409806) (lf 4362592287) (lf 4362592287)) (lf 16040960235) (lf 3260781)) (node (node (lf 125906229469349) (lf 1062971569863491678) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399367) (lf 120958896275516) (lf 14027399367) (lf 14027399367)) (lf 16980582645) (lf 963865987097739310))) (node (node (node (lf 2617319431) (lf 900806797093486616) (lf 2617319431) (lf 2617319431)) (node (lf 3288719375) (lf 720652908340822028) (lf 3288719375) (lf 3288719375)) (node (lf 12839492374438441861204) (lf 8781641058972081029152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841401)) (node (node (lf 1253401) (lf 8264979113515059462196) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 8781587004781436207116) (lf 12416622745) (lf 12416622745)) (node (lf 123709890896033) (lf 8707863122861712195676) (lf 123709890896033) (lf 123709890896033)) (lf 3162411)) (node (node (lf 122606352326811) (lf 130853897093134) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222010401) (lf 1153035862406725646) (lf 35738222010401) (lf 35738222010401)) (lf 138554371817700) (lf 3441023)) (node (node (lf 1384489) (lf 738665108095483912) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 122060555403356) (lf 7449747535) (lf 7449747535)) (lf 2023639) (lf 98966247473176))) (node (node (node (lf 1188972293469052934) (lf 8265006119719660945432) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288703017) (lf 120955675049996) (lf 3288703017) (lf 3288703017)) (node (lf 1135030266232520916) (lf 8191246171619522560036) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304359002337)) (node (node (lf 10404368998033204142098) (lf 1117018065336205412) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 12616957966) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315693605) (lf 3522881)) (node (node (lf 53328528777241) (lf 14765416540) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695665) (lf 120956614574106) (lf 141300197695665) (lf 141300197695665)) (lf 139654017630382) (lf 15436177510)) (node (node (lf 828755251310133384) (lf 130851011411976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698586323) (lf 7305649328194964455450) (lf 14698586323) (lf 14698586323)) (lf 17114816699) (lf 136349911810076)))) (node (node (node (node (lf 286739) (lf 138550948364346) (lf 286739) (lf 286739)) (node (lf 7315365933) (lf 8707601867903835865096) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553853078) (lf 8191345245313766752282) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224653501)) (node (node (lf 94567463469188) (lf 1117002669220626460) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859460773) (lf 8191075021639542636556) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144036915530088606) (lf 8191246178216592326704) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3326217)) (node (node (lf 51129505521677) (lf 1112503466297262088) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557073053) (lf 936836688792256526) (lf 106115557073053) (lf 106115557073053)) (lf 843817) (lf 3195229)) (node (node (lf 15235063971) (lf 1062947929356861476) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 129753378816036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2023669) (lf 864777999202385950))) (node (node (node (lf 872488965) (lf 136354877866086) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 8781587002582412951560) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376087579) (lf 8707655924293503942688) (lf 6376087579) (lf 6376087579)) (lf 141304358985967)) (node (node (lf 945853788618670227) (lf 8265105207707556298792) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564823) (lf 9445525676248111906828) (lf 1564823) (lf 1564823)) (node (lf 70925010313249) (lf 8781641079862801956934) (lf 70925010313249) (lf 70925010313249)) (lf 3277083)) (node (node (lf 8117414157133615939724) (lf 1112511163147206668) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 891816085010481166) (lf 8523341855) (lf 8523341855)) (lf 16846282987) (lf 3309935)) (node (node (lf 8412490009117514285188) (lf 76974940848136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114362699792520) (lf 140750105870396) (lf 114362699792520) (lf 114362699792520)) (lf 16980549861) (lf 1008911878976176192))) (node (node (node (lf 4764852231) (lf 9150296712871999160344) (lf 4764852231) (lf 4764852231)) (node (lf 4228243471) (lf 990868890009583628) (lf 4228243471) (lf 4228243471)) (node (lf 12839492372788973043740) (lf 8781713116566119088160) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808577)) (node (node (lf 88520954929289) (lf 9298167921729048674362) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 8781641047976964751372) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714698912) (lf 8781713150650979549278) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326251)) (node (node (lf 999887088878043286) (lf 12013797408) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 70922862534689) (lf 1153042459476590606) (lf 70922862534689) (lf 70922862534689)) (lf 138554371768492) (lf 10603749406)) (node (node (lf 3825541157) (lf 999873890375286792) (lf 3825541157) (lf 3825541157)) (node (lf 5302181903) (lf 129757271130206) (lf 5302181903) (lf 5302181903)) (lf 1153058410315284664) (lf 125354526933016))) (node (node (node (lf 110512261243017) (lf 1117002668952191000) (lf 110512261243017) (lf 110512261243017)) (node (lf 864788446912544936) (lf 140746884644876) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1135030266232471708) (lf 8191291207615796346916) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224751809)) (node (node (lf 120407060603027) (lf 9150548947436481200212) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311931) (lf 14898937870) (lf 68723839311931) (lf 68723839311931)) (lf 16443613413) (lf 3227975)) (node (node (lf 10625756967207516225564) (lf 16577822828) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9445602264933595545776) (lf 140747824168986) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449976881) (lf 702645114081869848)) (node (node (lf 3959808045) (lf 7674539163777948139528) (lf 3959808045) (lf 3959808045)) (node (lf 14698569875) (lf 7305703371390492999706) (lf 14698569875) (lf 14698569875)) (lf 2072701) (lf 105563719991326)))) (node (node (node (node (lf 1106053) (lf 136352327729216) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 8117360100739585015816) (lf 33538393350157) (lf 33538393350157)) (node (lf 8120967255) (lf 8781650062872800903194) (lf 8120967255) (lf 8120967255)) (lf 139104664395965)) (node (node (lf 1215997190170861574) (lf 8486285987109820284958) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098979476296319140) (lf 6936714439023520940044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 70925010329693) (lf 8707800048277673082928) (lf 70925010329693) (lf 70925010329693)) (lf 3260685)) (node (node (lf 103914654638235) (lf 1153019920025387016) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084401006900703232156) (lf 1153009474127265806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 991273) (lf 3162463)) (node (node (lf 88255274378863047984037892) (lf 1112503468981616688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 114361021104176) (lf 127008023060679) (lf 127008023060679)) (lf 2007219) (lf 1134993976845107230))) (node (node (node (lf 11074084997) (lf 6346382606463792283672) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 9445723832432693313544) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832853147) (lf 7674737335355692335136) (lf 14832853147) (lf 14832853147)) (lf 140204578824415)) (node (node (lf 10268893319) (lf 8486529186987256873000) (lf 10268893319) (lf 10268893319)) (node (lf 2023575) (lf 7674737324360576057356) (lf 2023575) (lf 2023575)) (node (lf 70925010214945) (lf 9445732873716808532038) (lf 70925010214945) (lf 70925010214945)) (lf 3211553)) (node (node (lf 18144022454287) (lf 135800423710734) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114341567) (lf 990900775847247886) (lf 17114341567) (lf 17114341567)) (lf 8389501029) (lf 3187075)) (node (node (lf 3154452519) (lf 7305541231908302716936) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 129755660517446) (lf 876611) (lf 876611)) (lf 16443547829) (lf 136352864755832))) (node (node (node (lf 13355901063) (lf 8264916047727113371672) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 1152998479010840588) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709890977949) (lf 7674638258362913259556) (lf 123709890977949) (lf 123709890977949)) (lf 8658067577)) (node (node (lf 101165338640520) (lf 9371954901322555981888) (lf 101165338640520) (lf 101165338640520)) (node (lf 1531963) (lf 9445732841830971326476) (lf 1531963) (lf 1531963)) (lf 15504023779) (lf 3408183)) (node (node (lf 1318945) (lf 11812134960) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 1071986461069115406) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7449927727) (lf 12080734260)) (node (node (lf 92919941079177) (lf 90169080578056) (lf 92919941079177) (lf 92919941079177)) (node (lf 184724396580942) (lf 140753327095916) (lf 184724396580942) (lf 184724396580942)) (lf 8523849851) (lf 92369446043676))) (node (node (node (lf 7379454317793297612932) (lf 8265096191712208519192) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105564995961000) (lf 7305604284502109274124) (lf 105564995961000) (lf 105564995961000)) (node (lf 105784551419033653416149022) (lf 8191345250811324891172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1157564759124410560)) (node (node (lf 8043492070650799079562) (lf 9150621013826612281444) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977645) (lf 720660604922314766) (lf 35738221977645) (lf 35738221977645)) (lf 1099008066820260004) (lf 3195211)) (node (node (lf 123705863954589) (lf 846775146571595802) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602263833815416992) (lf 108862389141536) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7449747505) (lf 109961364463640)) (node (node (lf 1342130966160048162) (lf 8781343808202534502408) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14832804051) (lf 8707655920994969059354) (lf 14832804051) (lf 14832804051)) (lf 68726792364093) (lf 95668786282536)))) (node (node (node (node (lf 1138823) (lf 15302459492) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 8117414143935113560072) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510256153) (lf 8117306070738196004896) (lf 6510256153) (lf 6510256153)) (lf 9445872513900345000124)) (node (node (lf 9961593105864873598982) (lf 1026930677478359080) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564857) (lf 8707601870102859120652) (lf 1564857) (lf 1564857)) (node (lf 6510338081) (lf 8117459208518689669180) (lf 6510338081) (lf 6510338081)) (lf 3211535)) (node (node (lf 121508719730843) (lf 16577036300) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 936838887815544846) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 893035) (lf 3318163)) (node (node (lf 125905692565667) (lf 999907980940656710) (lf 125905692565667) (lf 125905692565667)) (node (lf 117661167575174) (lf 130853695766576) (lf 117661167575174) (lf 117661167575174)) (lf 1859763) (lf 783720902490964012))) (node (node (node (lf 1351813) (lf 9150287705672744402968) (lf 1351813) (lf 1351813)) (node (lf 1062952877763625100) (lf 9445795890026731372552) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569883) (lf 8191291205416773091360) (lf 14698569883) (lf 14698569883)) (lf 9445881521099733975230)) (node (node (lf 10671546503) (lf 1117002670294368300) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 8781541968785162420236) (lf 8120705081) (lf 8120705081)) (node (lf 141302345490641) (lf 9445723872015111913552) (lf 141302345490641) (lf 141302345490641)) (lf 3195173)) (node (node (lf 52229017165839) (lf 120958292295694) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 1153030364848504846) (lf 12819226783) (lf 12819226783)) (lf 139104127639781) (lf 3539325)) (node (node (lf 11745419427) (lf 8707493781512778776584) (lf 11745419427) (lf 11745419427)) (node (lf 1794187) (lf 122059750096976) (lf 1794187) (lf 1794187)) (lf 974935) (lf 86871619387416))) (node (node (node (lf 9740061028098481635332) (lf 900815593186639896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130854635823270) (lf 96766418878476) (lf 130854635823270) (lf 130854635823270)) (node (lf 139103322218709) (lf 8707709969688055742500) (lf 139103322218709) (lf 139103322218709)) (lf 8658034753)) (node (node (lf 32437673631771) (lf 1035945575461994582) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393243) (lf 10334978062) (lf 138001394393243) (lf 138001394393243)) (lf 15504007331) (lf 3277117)) (node (node (lf 35736342749209) (lf 13960110160) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557171377) (lf 90170288537626) (lf 106115557171377) (lf 106115557171377)) (lf 131407411994799) (lf 14362435670)) (node (node (lf 101716168319113) (lf 114358336749576) (lf 101716168319113) (lf 101716168319113)) (node (lf 1835217) (lf 8117288053041151606810) (lf 1835217) (lf 1835217)) (lf 16980599003) (lf 105563585773596))) (node (node (node (lf 1269899) (lf 9150593950447406153752) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 8707556834106585333772) (lf 417811) (lf 417811)) (node (lf 140202833862871) (lf 8707863092075386617892) (lf 140202833862871) (lf 140202833862871)) (lf 3162371)) (node (node (lf 1286173) (lf 12013600776) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 891797393312530446) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 131407143526567) (lf 3342667)) (node (node (lf 864779649745649816) (lf 1062947928685772826) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15369576581) (lf 129753110380576) (lf 15369576581) (lf 15369576581)) (lf 8657936465) (lf 109961632899100)) (node (node (lf 3288703013) (lf 8191075019440519381000) (lf 3288703013) (lf 3288703013)) (node (lf 6376054855) (lf 8191246166121964421146) (lf 6376054855) (lf 6376054855)) (lf 141304224768221) (lf 126455112319016))))) (node (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (node (lf 3020201997) (lf 7305649318299359805448) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568553951430) (lf 8707800036183045177370) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719069)) (node (node (lf 1206988891270258692) (lf 9150341751067296202780) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33538930286629) (lf 7305631306099873546252) (lf 33538930286629) (lf 33538930286629)) (node (lf 1144037465621479638) (lf 8707709976285125509168) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211529)) (node (node (lf 51129237069837) (lf 936823494652878856) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021037) (lf 738678302235164686) (lf 139100906021037) (lf 139100906021037)) (lf 1108016365720617126) (lf 3342673)) (node (node (lf 1008911880453062808) (lf 1112497970618089508) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 125358554284164) (lf 114360215797796) (lf 125358554284164) (lf 125358554284164)) (lf 663601) (lf 774706006654812190))) (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 8117504215927661133832) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794139) (lf 7305703374689027883040) (lf 1794139) (lf 1794139)) (lf 70927023726687)) (node (node (lf 10403111059) (lf 7896161319033439420456) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 8191147079233580695564) (lf 1466535) (lf 1466535)) (node (lf 6510321697) (lf 9445669823322025230406) (lf 6510321697) (lf 6510321697)) (lf 3391763)) (node (node (lf 846764701413228684) (lf 936847138179645452) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523358271) (lf 990888681219162126) (lf 8523358271) (lf 8523358271)) (lf 15906726115) (lf 3309933)) (node (node (lf 125906229502117) (lf 1112518865231642718) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 122058407919676) (lf 13490512009) (lf 13490512009)) (lf 16712114405) (lf 1008901983371526190))) (node (node (node (lf 4764803079) (lf 7822131139562495524888) (lf 4764803079) (lf 4764803079)) (node (lf 7449485359) (lf 792710503452491788) (lf 7449485359) (lf 7449485359)) (node (lf 12839366271999406669852) (lf 9445723845626832846880) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658083965)) (node (node (lf 1677910025) (lf 8265006135112823734324) (lf 1677910025) (lf 1677910025)) (node (lf 16711622837) (lf 9445669791436188024844) (lf 16711622837) (lf 16711622837)) (node (lf 141302345474209) (lf 9445732885811436437596) (lf 141302345474209) (lf 141302345474209)) (lf 3195179)) (node (node (lf 122606352326807) (lf 135805658841102) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221944865) (lf 999920069864292366) (lf 35738221944865) (lf 35738221944865)) (lf 130307833233580) (lf 10201686040)) (node (node (lf 2751782949) (lf 792708304429236232) (lf 2751782949) (lf 2751782949)) (node (lf 5436465167) (lf 129757136912476) (lf 5436465167) (lf 5436465167)) (lf 2039929) (lf 102264782405656))) (node (node (node (lf 1188972293469052932) (lf 963880281621315608) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362477609) (lf 122055186694156) (lf 4362477609) (lf 4362477609)) (node (lf 1008927827197329564) (lf 8707755005684329529380) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304359002305)) (node (node (lf 10404369013426501156891) (lf 1117019164847833190) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 13288128526) (lf 1548349) (lf 1548349)) (lf 15906676963) (lf 3547567)) (node (node (lf 53330676293657) (lf 14764925020) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695649) (lf 122056126218266) (lf 141300197695649) (lf 141300197695649)) (lf 1144045712696983726) (lf 16644137080)) (node (node (lf 828759099802173576) (lf 140746616209416) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14295916691) (lf 7674584209669826576410) (lf 14295916691) (lf 14295916691)) (lf 16846250171) (lf 138548935098396)))) (node (node (node (node (lf 548883) (lf 13423345728) (lf 548883) (lf 548883)) (node (lf 7315234829) (lf 9445471630853560107016) (lf 7315234829) (lf 7315234829)) (node (lf 6510272597) (lf 8707854079378573721626) (lf 6510272597) (lf 6510272597)) (lf 141304224522429)) (node (node (lf 94568470126730) (lf 9150593952646429409308) (lf 94568470126730) (lf 94568470126730)) (node (lf 846777897163571364) (lf 8707583855704349605900) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1843297) (lf 8707755012281399296048) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 51131384602653) (lf 999897532694511624) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472877) (lf 990879885126008846) (lf 139101174472877) (lf 139101174472877)) (lf 8121016361) (lf 3244381)) (node (node (lf 1017911383462019235) (lf 1071955128611618852) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027664488512300269574) (lf 130852890460196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2056437) (lf 109961767116830))) (node (node (node (lf 2483101701) (lf 139654620758136) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 8191345235418162102280) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967087323) (lf 7305757417884556427296) (lf 14967087323) (lf 14967087323)) (lf 141304358985951)) (node (node (lf 2080579607) (lf 9150548923247225389096) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 7305757406889440149516) (lf 2023615) (lf 2023615)) (node (lf 8657838161) (lf 9445723866517553774662) (lf 8657838161) (lf 8657838161)) (lf 3293467)) (node (node (lf 990895282651873420) (lf 1153019920293822476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575611) (lf 990895278289027086) (lf 12953575611) (lf 12953575611)) (lf 1126030764565946594) (lf 3391859)) (node (node (lf 8412526037914533249156) (lf 5682227753418909384712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 114362497499206) (lf 745551) (lf 745551)) (lf 16980549845) (lf 1116998270033264704))) (node (node (node (lf 10134560903) (lf 900812294651707416) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 999876089398542348) (lf 7449468943) (lf 7449468943)) (node (lf 12839492374438441811996) (lf 9445795903220870905888) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658083937)) (node (node (lf 101715631349897) (lf 9298276008120105762874) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 9445723834631716569100) (lf 12416524441) (lf 12416524441)) (node (lf 1153045214564941984) (lf 9445795937305731367006) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440943)) (node (node (lf 999903581619609754) (lf 12013830180) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 70922862469153) (lf 1062971565098647566) (lf 70922862469153) (lf 70922862469153)) (lf 1957999) (lf 11275427880)) (node (node (lf 2751766537) (lf 1062924286097997832) (lf 2751766537) (lf 2751766537)) (node (lf 6375989263) (lf 130856782774366) (lf 6375989263) (lf 6375989263)) (lf 1153058410315284664) (lf 136349643374616))) (node (node (node (lf 756688309476966532) (lf 1135017067461705752) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 864788446912544936) (lf 5903651734897633214476) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1826911) (lf 8707800041680603316260) (lf 1826911) (lf 1826911)) (lf 141304224555201)) (node (node (lf 120409073885339) (lf 9150593983432754987092) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064504365) (lf 15838576654) (lf 33539064504365) (lf 33539064504365)) (lf 134706081079461) (lf 3260743)) (node (node (lf 10625756967207516225560) (lf 15973376110) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9445602264933595545760) (lf 90170691190816) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1056879) (lf 711652313336627224)) (node (node (lf 7181033517) (lf 8117261021547782684680) (lf 7181033517) (lf 7181033517)) (node (lf 981902380739747986) (lf 7674638252865355120666) (lf 981902380739747986) (lf 981902380739747986)) (lf 70926889492573) (lf 123155906297886)))) (node (node (node (node (lf 1138821) (lf 138551351017536) (lf 1138821) (lf 1138821)) (node (lf 59927477755949) (lf 8191147077034557440008) (lf 59927477755949) (lf 59927477755949)) (node (lf 6510272537) (lf 6493992592248802672672) (lf 6510272537) (lf 6510272537)) (lf 139104127525053)) (node (node (lf 1216014782356905990) (lf 9371729702649489375262) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1098981675319574692) (lf 7305649320498383061004) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332690051105) (lf 8191345257408394657840) (lf 53332690051105) (lf 53332690051105)) (lf 3293453)) (node (node (lf 121506840682651) (lf 1153057303420731400) (lf 121506840682651) (lf 121506840682651)) (node (lf 9298023808194401697964) (lf 792723697592205326) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1925227) (lf 3211615)) (node (node (lf 88255274414894044026257412) (lf 936857586157355078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127007083520135) (lf 120958090969136) (lf 127007083520135) (lf 127007083520135)) (lf 2056419) (lf 1144001176099864606))) (node (node (node (lf 1122437) (lf 7084252369413516525592) (lf 1122437) (lf 1122437)) (node (lf 846773498580074636) (lf 8707863076682223829000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967070931) (lf 8117459193125526880288) (lf 14967070931) (lf 14967070931)) (lf 140203773386943)) (node (node (lf 14429659287) (lf 9150611973642008690728) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 8117459182130410602508) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025212113) (lf 8781713137456840015942) (lf 123710025212113) (lf 123710025212113)) (lf 3277089)) (node (node (lf 52229017165851) (lf 98417296834574) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325103) (lf 999907975236206606) (lf 12819325103) (lf 12819325103)) (lf 7315693613) (lf 3219847)) (node (node (lf 11745435815) (lf 7674476113383164837896) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 130855172161606) (lf 876635) (lf 876635)) (lf 16443416757) (lf 1117015862219309152))) (node (node (node (lf 13356032135) (lf 9150359763266782461976) (lf 13356032135) (lf 13356032135)) (node (lf 104465417232550) (lf 84671790792716) (lf 104465417232550) (lf 104465417232550)) (node (lf 139103053766869) (lf 8117360116132747804708) (lf 139103053766869) (lf 139103053766869)) (lf 70926889590849)) (node (node (lf 828750302635278472) (lf 9298276011418640646208) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124059) (lf 8781713105571002810380) (lf 4094124059) (lf 4094124059)) (lf 15772459235) (lf 3424567)) (node (node (lf 18144022470681) (lf 16577331248) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691323553) (lf 1153051255569743886) (lf 106115691323553) (lf 106115691323553)) (lf 8523735087) (lf 12483387450)) (node (node (lf 97318121824393) (lf 96766150443016) (lf 97318121824393) (lf 97318121824393)) (node (lf 15034097864) (lf 140753461313646) (lf 15034097864) (lf 15034097864)) (lf 8389615675) (lf 94568469331996))) (node (node (node (lf 900812294652502150) (lf 9150539907251877609496) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105564995944616) (lf 7674539165976971395084) (lf 105564995944616) (lf 105564995944616)) (node (lf 105785658228184424664121374) (lf 8707854084876131860516) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1157564759124213952)) (node (node (lf 8043618172539944263818) (lf 806221308240166920) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311925) (lf 738675003700232206) (lf 68723839311925) (lf 68723839311925)) (lf 1892455) (lf 3244363)) (node (node (lf 106113677893785) (lf 891811142845382682) (lf 106113677893785) (lf 106113677893785)) (node (lf 581699) (lf 114359947362336) (lf 581699) (lf 581699)) (lf 1056877) (lf 1008889888743620632)) (node (node (lf 1342130966965370924) (lf 7305631303900850290696) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16443482325) (lf 8781442897289941483546) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672658419772) (lf 102265856147496)))) (node (node (node (node (lf 1204359) (lf 15436677222) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 8117459179931387346952) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120868889) (lf 8191093047033168429088) (lf 8120868889) (lf 8120868889)) (lf 9445872513899808129212)) (node (node (lf 1204243) (lf 1035937876733116456) (lf 1204243) (lf 1204243)) (node (lf 1515687) (lf 8781388846397831544844) (lf 1515687) (lf 1515687)) (node (lf 70925010329681) (lf 8781641074365243818044) (lf 70925010329681) (lf 70925010329681)) (lf 3244303)) (node (node (lf 103914654638221) (lf 1112477078286237708) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808193998979228) (lf 999889283538255886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 909419) (lf 3342687)) (node (node (lf 99517413531813) (lf 1112511167039520838) (lf 99517413531813) (lf 99517413531813)) (node (lf 126457260597382) (lf 140749300564016) (lf 126457260597382) (lf 126457260597382)) (lf 1728691) (lf 864785695783780396))) (node (node (node (lf 1105927) (lf 6346391613663047041048) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9445804897225986129928) (lf 1433647) (lf 1433647)) (node (lf 16846119067) (lf 9445669802431304302624) (lf 16846119067) (lf 16846119067)) (lf 9445881518900173848766)) (node (node (lf 14429708439) (lf 8265096202707324796972) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 9445624755439914237964) (lf 3825541145) (lf 3825541145)) (node (lf 123710025113761) (lf 8781650092559614853200) (lf 123710025113761) (lf 123710025113761)) (lf 3227941)) (node (node (lf 52228882915343) (lf 122057803939854) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 990906273405468686) (lf 17114325167) (lf 17114325167)) (lf 130307900350637) (lf 3359103)) (node (node (lf 15503515811) (lf 8781280757807751200776) (lf 15503515811) (lf 15503515811)) (node (lf 15705260170) (lf 129756331606096) (lf 15705260170) (lf 15705260170)) (lf 2040055) (lf 92369177608216))) (node (node (node (lf 1188963496369373188) (lf 7822257240352062128152) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450033) (lf 103363488743436) (lf 1450033) (lf 1450033)) (node (lf 123709890928797) (lf 8781496945983028166692) (lf 123709890928797) (lf 123709890928797)) (lf 70926620958785)) (node (node (lf 50029859676187) (lf 1117010368754810966) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295844221082) (lf 10737680398) (lf 855787295844221082) (lf 855787295844221082)) (lf 15772442787) (lf 3309885)) (node (node (lf 53328528793625) (lf 13959618640) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557105825) (lf 96767358402586) (lf 106115557105825) (lf 106115557105825)) (lf 139654017663206) (lf 15033524320)) (node (node (lf 101716705222793) (lf 120955406614536) (lf 101716705222793) (lf 101716705222793)) (node (lf 15034097864) (lf 8191075029336124031002) (lf 15034097864) (lf 15034097864)) (lf 16980598971) (lf 116558702215196))) (node (node (node (lf 1155085) (lf 9298275989428408090648) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 9445426597056309575692) (lf 1482931) (lf 1482931)) (node (lf 123710025162911) (lf 9445732855025110859812) (lf 123710025162911) (lf 123710025162911)) (lf 3195139)) (node (node (lf 18143888236557) (lf 9127780360) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557187757) (lf 936833390257324046) (lf 106115557187757) (lf 106115557187757)) (lf 131407143297191) (lf 3178833)) (node (node (lf 1008894837821505688) (lf 1071955127940530202) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15369674885) (lf 130852622024736) (lf 15369674885) (lf 15369674885)) (lf 8657936433) (lf 954848892238331932)) (node (node (lf 4094042157) (lf 8707583853505326350344) (lf 4094042157) (lf 4094042157)) (node (lf 122609976631495) (lf 8707755000186771390490) (lf 122609976631495) (lf 122609976631495)) (lf 139105067180253) (lf 136350717116456))))))
set_option maxRecDepth 524288 in
private def p24157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12163218d551ab911866be82d382c603740aa807d00f6118424282d30f6217e43c642d3973e03741de85cf1aea12343b5864d0b8a358c3b382d30ed1173e3cb87950c9a1e4c2df82d31ac512162308b9f02c60ef42458d750f221e34329879688c3058c1de848502aa01f403d847d1a9a12e409441638b9e03740aa81631a8a18ac3b4866508c118ae0aa81631a8a03743158665097a35d43ca462b81ba1da45cf85c105a635443b345f99aea118425b827902521dea2e7c16302aa35146b1875888c3055423084d285a70b4c2e74485891611f21b9c07d066602fc0a542d985b21eb46b0877685b30b643b7877285b3059c6a04163890a1d6206ec0dd0ebe058c16c83730e8d0b6623e816301ba055416c447d82aa01f40a68d7686e7055403e815f0e960ccc0a580bf082e1d7216cc2cb05b2034a179c46904f10b660128017003a02dc43b416381ba05543af87591aca059c1a887470166034a06ec0dd02c61d6206ec2f301ba055423e8373065e17e431582d906e21d4c3ab8749061a07b43a8462b82ae1d1a2fcc0dd02aa11f42eac373055a034a23ec0dd173e0b3416582f31aea1d9c3a386450ed611f4196c4190eb90bce324874a85b30cc46a340dd82c603743ac427980fa01ec6bd8a71021a2fc206ec6710cd2190c324815500fa01ec3a5876b0ece35cc6ba85b9065a17542d184b90c561cfc3a187410e761ce436c85f9025a0b7c3a4875705e609e406e82d88bf30b9c2fc85f70a721d4418682ff0e921d5c081827905b119260b1815500fa053423f86490eba1d64199867102961d9c05984190e8d19260aa816305761d621a8c07d064f0a8414e814a857701f46b5416382aa058c5cf8649057635143b542bb9af21d2a0b1c6431af235c40aa807d00f61d2c6a2814d08de1dac2dc85d51afa0c9c31587470e7e058c15d87410e921b8c09682e706a135f603e81550166052c14e80d29af703fc0818aa49af335c41a1815500fa01ec09981291a9935c66b88d7909722e7c6b186490cae1dac3b385c1115535e66b88d778e9635d603e8d7317e604d45944d7380fa04dc09e8af89ae3055403e8d45029a12e45cf86490ed535be216813f01c935b615683729ad70ccc1b982a1029535a666f868e9acf02fc39ec3e308151b9e37687310d3d1b9637286e70e7912160aa807d004a005c00e8d65029a12141a0814b10ee1d7c0b387469acb1d2c0b0875e9ac71d2c0ae87468edf05843b74d6182ba059c3c84d5f867a095a230c4611a9b1d246a6874a951b01f403d8a8d14de04fc5224d5d8eb21d9c326876a9ab729ac6acc0ff16d5355e2df82d10b9d17362df85cc9aab16fc2e74d538b32187219fc33f0ac1214e429865d0cb61eb232fc65f0eb1354632e87589a9b05643ac4b6780fa01ec6a68d5114ce03fc5b34d5180fa04f409b8adc9a9f01f40a6807b14de29ec521813d0e9534b6230817b1a590c2e13f830b058216c41494d2d80fa01ec6964d4d80fa2b7c5bd8d4b827e2d6a32ac6550cba1ec26a4c6550ed1351e1b9829f04ad351603e84810299350e2d6861c9a83057c3c6429784fe0a5a16fc07d05020b7a69fc5d90c3534f607f8b60829f04145b9414d829a0ab40a74d3b82d634e634887370d6934de5b0810717492f7e16b8bde85bf0cbc16f4d358b7e16ac16385cc9a6713542824d318bca18f2697c10d16b534b6188812c9a5717642d048578b6a0a52429c7af0cc21eda31dc10701fe2de2148c27f05210a5613f829484b7176431d425984b20aac12d441b90ae106c4294623886a03d2147c27f051d187e311858f0c3d34a614085df05c5349e2e280b707c610222d3c5bf0b4e21ea692c5ad0c42348e2cb84f49a430a0416f46d38b7e34821aac5af0c410c8e191835505321b4c37148a98b7e22a21bac5c3037e137428140d98b1e16641fc40d181b20a84068437186ea0a741b84d2185a216a42e84d1f853a0aac0f24d1d824200ec0454d1b859e079a68cc0391a1d023603d82330072023268bc2c903ce0aac1b645d3859a174a367c03b0709094612882990d9e1ccc36b48ad8b7e22b268ac07b00760232456c2d10ba518fe45682ad0c7d22be112808c915b170420485990c7107a60dd850683c7078c14f81e890f70b442e84877816602c424483bd005121d643a887710f6103c43e48ab85a6174a454c2d30ba1229e45388af1166103c45548a7914e22b420888a8914f105420d88a690eb21cc43c841110e921ce20a841b10e5344e0e084d50a0534462d385ca9a1f01ec04646c58e6a1b12686c0fd08d5342e34a8d098e561c42365c02f039e0182341c6830d95341e29283be8d831c743604d05886e1682681c5250a8d1b1e39b86c69a03013467fc249013133f604c8cdb99b61b1a67dc43b077d33660188cd9010533e60e48cf7808e018267ac51f048e07d22e7c5a50b9d33ce16781e08e5f1cec39746e98e6a1ba2678c6bd0e6e1a1a369c7410da533be0ed807299db1b1439a868e99d7013404c4cd78682176466b4ce98132339e1d881f499cb1a3c671c7350d35338606682b699bf1cd43544cdd8d56336e39b869c99b3065434986bf8e621afa66bc5c10902199431e4cd58b8606ec15b4cd3859e02dc20580d500a601b41cf4177859605dc06948b98a12144c45c4cd18376140a0d0c0b7081106660cc81a10051) (q (ReplayFast.packedGroup 6 0x37961d3805300e102f63188486817302e405e80289bc7338c04b4de18d5a1a8404b4ddf8bda14ea00fc01f00e137760c481f49bb712442234dd98cfa1a140304dd7870637562d984f49ba70fc41c44dd180a600a26e7cd27073937361228dcd0d3a02626e6c6c70a3a091436b801103e9372e34286e9071d372601d808a9b8f010467f4dc5899605fa6e1c24f03e90e4e27b83fb072537061b482749b7f0edc2254dbd89d613cc2d04dbb88761d0a6dcc6310ced36de066872a8e8b00dc02983a700e50a6614c87449b6b13e41c84db38082017a6d8c02d0101334e1fe871c915f010404b487384321dca39dc04101311cde041800101311cd62f2833b05c11cce09f8d6f0e63001c04b472b83ae077c15b471d809a0e3a38ac0410d1e1c2667180988df7026400481f48df30f8c669463f8b8218fa370c07b115d18a621088728b7316e4314439386ee0e4a1c6c37707190e461bb8390871f0ddc1c745df8502177a14cc73305311b3637086cc8d871b8436146b18dc21ac2352c6e10d491b5e39b86d680271cdc00946bd8e6e1af2052c73b01491b7e38e86de8def1cac38446818e621a02376c7310dd91a9e39a86a68cfb1cd433e46f58e6a1c521dcc6f907711bce37b83b88daf1bd41dc46d58df60ee2353c6f307710a6636b82988cff1b5414c40a58d4e0292009c67f00251a0634080128cfb19f40094daf80fa05326d6c113011533ae1e68cea8ca70fac329425b8b82096a699c5c31a65188e03e8622915716fc4554d118b7e344243dc5bf10f5344e2e18d1283d3170c0f440f780fa03da079c07d01e503e603e80f881f701f407d46398b8218e2172c28105c90b8e14082e28c83170432040f580fa03d2047c07b011d022603d80888ba316fc2e845cb8b7e172a056c28501590a4e13f82928a0b170c28245018b861402668c5c319a1140e2e185028a0f170c283418f8506063a045c07b011506862e281a0880f171420344098b8a1022206c5c508191c6e395871a9b5700f41fb8da989e60e226bac4331ae9369e0ef81d70286050415b4da587fa0ee41c786f50e6e1baa396c71d0e59368e1d683849b43013c6d0435786ae095413a4da180a20ada3bbc07b0eed367e21784bb09111ec603d81210f611a36370868c9a3b1724471407980f6347203bc077002a01e26cec5ad0c35366e26183dc9b3317d42254d79808e1d4a397c0c9094e05c22c5c04714f106ce14c858b0e5e1b520d5c1b3003606aa6bac4310b412f6e5ed810b1af12f6e544810517b530c634186ae8f7319dc3dc86788d571cdc35546b79aea1ada388cd750e2129ce5fc8a8514e6040c5584bf9986203fc0868bf8986330c40838bd89b2f07440324d958d0e1a4639b86909b27068c0f14d91869e2eb26c7c03d070936360168d809b1710bc2334d898bc618f25eec4bf07b92a2e34887370d0e29e23c6c047005a020c34887370d0e1e3253cc0c900bd29be537810b0202043c53c4a6f951604440848a6e95172a2c0828bdc9b0f1e540b44d8586920bea6c1c3e30b4136060e88cf69aff03a400681f89afb0b5c4f64d7b85ae302a6bcc10114ed35de0808b629aeb1cac3454d7381920192033c70d0e010196033800100c935c606281849ad70ab41b54d639ac611926b3c3f707ea35126b2c6950f2a05c26b1c3f71ac30fd46a34d518f0e18c424385c51acd102e24385c5017e102a170c28105c11aa635487350d65174e21785d28d731b8435c4d479a8a0efa39ec5c50e793516296852b0b4134fe21787871a7e122a6a0c4c507b11d0e26087429a6318dc2454d2d898a31061d583d890ef18c42b147b98b4a18822efc5df05c11ec6019808a892b125422547af89920f72226c3f108991eb625e83dc8dbb1cac36e46998dc21a623cbc3c317651e5639586b68e1b1cdc38647938b8a102a3c8c2d710191e360e880608f0f10bc31884b909151e162d7861a8ef7042c04247778242022a3b9c02d01051dbe2e285c109191dae2e285c1090d1d7609181868ea700b403046ad8e561ab23a1c63109151d0601b80748e7f014c1d3839e8acf095c2b34739844609b2393c285050600a2391c1d10ff11bf625184b118811b8e37186fd0932128c66346fd8dc632f42488cc08dc7126c25784a519710246011801901211b6666a839e8d3701cc03882cf01a51a2601b83848ce31c743934669859e035a32ac3bb0911194e05d84088c9b170419d8d308c7b170431e464985a2079a322c6550f5e19643dc462b80be17e634d87350d091756150829d02a5174e25d84688b9f0104242c0830d221cdc343805e88fb1bf41dc446181060dce1ea83118d321b8438342f386e61e22169c7310d110aee2df85d284f30b5c3ab416384ae07042af40dd81ba1da413c816302aa0c44169837084f309e40b1815505e60aec169c46102c6055433382d308f90bce23080dd077a0bcc3c2446181ba1da413c816302aa19bc15dc2bb0e950dce3c381ed0f1509e60b181551aea0dcc3a4815b02ae09e43af874709720b2c2ea43739aea058c06e837302aa0b4c3b483110cce0dc21b9c16301ba34b43b442d3877a122c1b9848682cf1cdc391416382c60b4c230815500fa0ef40a68487017e0d443af875902ce034c3a3446181ba1da423082d300fa05540a6847f06a2058c2428b9f0cd60cb63b3832d0e8d) (ReplayFast.packedGroup 6 0x1c141ea47e1848a02623efc7e50fbe10443f04ef580820f1c77a805e890b010401684849edb1b140f94f6b87823da625883d49ecf009c0d74f6589420f5273ece7d00dd0bae17588069ec700dc1c44f61879a1c727afc3c707a93d7609f88ae9eb7086c0434f5988ba16bc30c4f57824a02227aac39f0f253d4e03683ac9ea336f4473c03d0711227e47388a10a16227a7a7c2271e293d360208ef100c13d2e1e1849907a90c66140827f06313cf679e8aa29e93048c18d40b58166054a058c0b5016200a27a3c3c701313d161e3862b808218ac04c446d8246183c236431982460d8c30783188e67337c67183cf0e653d0e020804d13693d0605d802891c7143c41048db8d5a1a54043486d8b6e0a52434c0410129219e43388db10d2105443648db8832105c471486791b6219c21088de9e7f01341e6809c99bb0eec2a248e78a2a143447348f1877623be2e185c10abd23b6020806091d701541cf48e5877a0aa443ac0590e4d18a666e8d6e882721d431488e5082e104c47748e591da10744784629883e18a420c88ea913b2274289851511c92276450851111393cf61fe8aa69e7714cc3534de38082378c3474f398266122279bc73101c93cd668584469e671c047974f31809a0e42797c4a307a93c963488ce31e4a0202796c0331d453cae0928229011d3ca616781e49e4f0d7c1394e1799c2385a792c001012d3c8e28e81f89e43011c1c745dd887603da2edc5db0bba0efa2dcc32b0b713c7e00a802103613c7612381f69e37169c36983869e3319e433b85a510f53c5e26283dc9e2b14942a44f138bb218f224ac42909293c4621783be9b4700f46d14f0f8062087c0414f0d8c621592785c22501111b8601c86e09cbf397c07a4f098776151a783c117086a119a782c3bb08cd3c0e25c80bc9e0312c477a8a789dff3bec18887289dfb0fec05e4efb805a3be608680809def0f04258858b1deb19fc1ea4ef38242394a778cde30d093bbe1dc8d090889391e2a685470bb6391a776c22704ed383e10381891c1d3b963488ee50e020f52775c4651dd314a429383f71dcf0fd42d04ee5808e1a3c34986e905a6017c20b838e9dc70da413b4edf826a0f1c76f83d49dc31a943834edf8dfe338c4574edd826a025a394c4ab07a91b0e36187288cff1a3438340a5814a19fa76dc60b08c93a0e2788e829b4713c46d14ed98d0e1a1435e86e9032a14241c84ed78d2e1a3c36086e90722143428481949da706240ca4e4b878200b47258ed29dab1bb43814ed3808e1a1c3758ed1872235e62868d789d9f0c440414ecd88561b5a368cce30da13b2e26a839e9d93338c75b4ec788760542762c5250ac53b0e0e7802f09ca396c67881949d8300bc6e54ebf838a09c275ec4d50b413aee21c84371d353ae628e86a69d6f01341e680968de71bb43794eb5893a04f41e7804d07fa11d438f8eb38d4a39aa748c0c91d213ac628e86d69d5f11d41fd839c9d5b147410181f49d5714740fa45df81f2177c07a4cff87a233fa754c11b011512b62f784ad089d3a9e1278cea9d4b11a423385af0bb61682751c22d1a1d3a861f183f89d3f03642974e9d887e10f474dc4e709da168274cc3fb0c62123274bcdf51cd61a943894e959b86336c6754e93826a22ba748c0411ce93a3e0df84dd031d3a362d684f49d17104c0b54df5892e37d26e5c58b008e0f241fe8dca9d1310bc2324e878d0e1a446d84e85826e10b40724db5879636d2741c22703553a0672483be8d5310ac09a80e50d5205aa73fc0411515378621581351bc2039273ec021035d39ee24684891cf318c42694e7799b6026a73ac13d093a39ac739c16b1ce31e543504e6f8d0a338c735c3cf1cd539b606887ba9cd704f404b4e6981a21f22733c04d079a04d407f8e65812e33940404e638a4a398603e8cfa9cbf11ac07c85df8672177a72ec4f11c45396e0e78cf69cb303246d94ce9848a06246744e578066022a72ac23300720222729c22d011d394610980829c9b0ff472648dd87fa13e627c88dc8df30f3c09f809a819b033437c4e4f898e11a2726c3cb09f20e32725c691010539262948e478a4e168214bc5b5052d39161c8823f09ee1582721c2071b851c3e376870e9c830ff41c74dc38a3e06246e14e3f855a096a71ec3cf0e75387e1e78e1e9c77009c0d64e3989e2363a710c213039238846bc4e37858e0a4a71ac3910dce33aa719c7731b2a1d4a718c00919b138be29e83be9c5b10f42d04e2b9b2a020a714c5451c4f18446ba83be9c4b0cdc2ef4e238a4a089c2a34e219b2a1dca70fc13f012d38761fe881a9c371bac70cc691010d379601b8de49c2f1cac0374e158c16151237dc6970d1e1a0c67186fa8db30e9c2788688819b14940298037074e37941c18073073a033c0668d270db218dc12a85628df3014c01b83a71bca1a241c1807309ce075c28186f89c2737fc708c69d0d220212707c67d1c11383616185b70525382e1168d149c131a3c0434e07807a13c41c44e058cf619e42ec86409c070cec2f286409c0313542814dff848a33aa6fecce70e7537ee1e8824f0e7537e667681f49bef0f8c2044dc787a2371a6fac429088d33860678ce09bb710a46ed4df38d32020237cc6f9074137c623a8def8e361bba6f6c4ed0a9616bc1c44deb8b5e18726f4c6e90d09379e2a584630711))) (q (ReplayFast.packedGroup 6 0x1aac742506d8c0e3f0a835c5e705c50e8e27f83a2a06f040416b9036a0d3063427045eb8c6a17aa833c631097219e2832c6c71d55418e0538028a0c309fc14181aea0bf000c7cc41dd85620a7c06941d583ba075415b505d87fa414a82dc51d0412377282cc42b02120ee282bc4a10df9415601381a88d87147476986c30a753fc67f8870b1f2d414e09b842d08e9414608d904f886a03da752cea5077d38ee199836a9a5f042c5bb463b8c7634bc5b24d3d803238ea5fcc10b1a7929be03f8a6f17f1413621581070895127e512849f1441412e1af831ea0930eec2a4504796f204445b94c5f840e082c62f5045885610a44f8504387820f0c51050418456185c2a6503f8b860e8a81ec22b1fad37d60868df4a07715141dd8464a073011c6da428b83b20a2a81bc42d026e039a716c285050203e2037c1dd00dd10fe21f8e2c9e3f0eec2a544258b9210922d8cf1f052716c4149428b851606aa81ac317022a0b92819c60d1e2540c61388273059207927d4c6170246174a73bcff10dfd0bf610582fc9c1f00c47074de182063782354c1030d51339e0fe8ce68e6f0f1c39b4d69849e39da32bc1071ad10af632b82bc9f370f247cd4eb3879a3aca7d1c3cf1f453e962158fa8876734447d2401180220eca669c3cd19a53e560168f9491cb0a9c4724f31879a3cc2236c4c708d936ee0a28dbaa05f00ec1c1486d858a21b2329c5c50ca540b628f81f8906320bc40c8657106140ae1af8276a05310d41df502780a60ea4677502587520f6a7e7c5c91f9d408e380902189623d7a80fc617201540762148474867f0cfc2af501b87fa40662e488dea02f0ea46a0501589aa3342233c42f0976119a809c3a70d1140461d58688a01f130c1eb500d88663a6a805c435023a11aa6dbc11505b6050c079472b8e5601c46db80728e5701440278ce10e5601da804c1450876045407a5007846a343a802c49d07fa0f2423a4fd3896e0f72680c04d079a3f4c6804cef806a33ba801c70120030f1c7974fff8472345234dc03300a61a6a229c453077d3ff61e1849307a93d961e18f649ff701047354fbb9f761a4a737c0411cde29e27fcc2330a95208e3e5841910453fde2d485ca9feb1b743424ff387ea11446a34ebf847e3afa7c6c02d1b1a36547c64ff186ee10a41e486a68903120431e4fef87823fb616987031e5d1c160238a72888f111c1e18d090e093fae3488f329d5f0f3c7574e41806e0e9c1c14e25839207f4020802f19ce018238fc13d079e125c214871e9aab0f1c3944ce9879e025a673c68519c61a1c3638ce89867091467387e097bf0f8c2034bd987560f6a183c3071c4929ce1e48e408dcb02dc069466d80fa2f7a2fbcbd9027e30ca2ebc07d00f6168e5378a7286a7099c32e8b9e857b0af42d182ed0bae0d4c37285f686a319b41668d5481af0d4405980d695eb01f458482d715e93fa61048a8e9fcf048c7f04fe58b4a172a7ecc07d1fb10cde19b82e49fc70cdc2b14fa5804a005c69a88ad035d378e1e38de31b6107de3628cdf03ee07cc1db800d01d139de1e88e771b8535a62158fa51ad202127f0c60f08d13a1e158825c8b6b00b40208e8700c10b0e16185b5034a0a52722c311010938660168e18858f16ac1634dfd8d1e338c34b86831bf90b660aa8daf05b10b1e16385d085230b1c2d582908dbb0f3472242fd820a0b5c04382fd0dba1a527efc63d0abd3f7630685489fb7081c2304fd9866e34827ebc6170a91384e1008e129fab16a44544fd38dce36d27e8c2ad08113f3e4108fcd915622b403b471f8e3e11d2186c30d06e13f2e08680849f9304947de4e51806239427e3c6150b413f1621784b709153d761e78f5c9f7b00e47de4fc39a8a3c427e0c039045e343a7dfc347021e1cba7dec22f01113c7628f8f1c9f770b4c6b94fb9897e0f627dbc04d1b69019e033844a8093012409c80969de33bc402f4fb580420dd41cf4e5b805e396a7d9c04d1b6a1bc435283d101313ec61d48053073d3ebe26a85008e3f1c7c35280969f5b17244104cf79bd2018a3aec0331a1d1abe0238cf71bd236d21dac35f0eb90ece1d9800f076a3ea416b86af0d0607e27d5c11f045202227d4c2d7021203a27d3c11b1cad025609a816d0d6a1acc3558ce3013602541d7800701c90506053814101e93e9608380e49a17342c0424f45849e3d121c3c037070d3e8e09e8f4c8e3b0f3438e4fa18962032477a4f9f8a4a3c446c483be9c8b013467186e91c8a0262146c1ad0356063414685a08773147410682d707721b54356868301d200347914f9d846a023a759ccd3009a3acc3784f9b808e0ff46f8838e9f3310ac08180e49f2f043c24b84291b313e5608580869f2712bc1ea4f91874a0e02757c4290dea338c24b8e6b027a00fc757471d8dd2338c026871d012e0fec79c4f8f808e0e423a0c39f09aa140c66882b1053e034c3a04f8d8432020a7c5cd7508c93e2610080829f0f12dc1ec4f739ee62edc1e68af09f0b03243e44f83874a0e0a34dc3a900e20e7405b869a9be7112c6f987129f0302ac1f74f7f897a0f5a7b9cf7317823df61d283da9ef716bc1fc4f799ad202027bbc60d0a993dd61ae81d904ed3b6e21784b91db53dce1e38af09e6b3cd40424f71805a3bd27b7c7330d1d230e01d8388917f230c20f88be9d9f0f540fd8ece8e0b) (q (ReplayFast.packedGroup 6 0x1a543ca869305a61a3c66f86970d0612c46b980c90fd207140b881fb22691ab607f915b126e00c410380810d2e1a5434887010d061ab425887e987aa0f14879894505ae149481e8938862b0a043f540e381fe0a9415480db02960c5407181fb20460212071d125026a0f1c07f89050d1e338c66f809b012e001c07181ed0fd124160408031129d0c5607f81351bc60a9415480db02960a0413f87eb05ae241411583150fd20d0c1b081ed122a12d404a50e792620f1c8b190e68e63338c66f8730a2c70004001802b006237844c49161844e45328abc71122ae25328afc8af012e23dc763c03f220938b615282a905020a140798ec71c594576127851f04161bea8adc2272249455e8ab8281050a246c498894b078e01f48a2843501fa047407d89590266082c042868f19c6026c1278d0712dd3b26764868ea2af24c448d89651aaa0434380869101020214015803122ab07ec4a7914d850609fc27881b092ff00b47d04711929a1c444a9497b9cd604cc8ac493fa29a252a49ec0fb087625a2449c2d711251c46796822d00f600ec047872701fa00fc4bd83af078e0f141e188fb128a24fc72e8525126e3c4478a893d0bda1b2c2558711089525ee79688fd126200ec03d8727007e08b40479155115e3a4c73580990266455c16987031aaa456408d897b085e093c683897ea2b30a0414289792296268a8abc03b00f61c9c01f827f019229e4032802f038a3a0c4a751558d42338c3ca86ff1aaa259407e811b0192252c258813502d5437e01683c70d1e1a4c67182d321bd44960ed91248f7f073c3df515389ea0e228a8c2d712b13a1675886ea951700b474280ff000e2a2a8a7c5250ac10dce1b98db09ba30a0c1428dd0a29b046c8a2514b887603ea8a4c11d2289451e11a8088a28b10d471651439c8e18442a64ddf89c6377c232512b821e44aa84cc6912131450626d850283d307a47d78375035944fe1148d14a1270b74849513d8716368a81dc60b20754036218900ca277182c2a65139805e032467b51379aea12e4232867707ea18bc2d0447387960ff438286270dde1c6c2394f69840a3da289ac34304ed44ce01791329ed30b5c7b45133839e1aba898c37708521bcc382512f845244b608c808e99ef011c0e78cf71b6944ae2fa844e868b39248704299868a0a62894c4e31da5441601b87269eb704140188f5aa0a7135c297858f09e90c5618b83150c2e04a238cc719010540b62cc861a9ed3062481647198d223da2072c3fd026e414c21681010e2e1c6435586ed220a039285cc20d2171449e61880e2856f25b44b582b6a24b00d486951238ade29b2890c205155d447e46e8a9aa23b160c56d4d538b26354a88dc369098e061a69bcd37020a04445b2511981fe2da24c6c207131942ce11590b2a22f15c42c18c84a22b03ec07a811505c13a2e30b8e8a9f8f183c74546038c063f1a62ec20f18b914f629e84648bab17540be5113a19e274a073c0e301ce00341db81f8a22314247984f999f3234f2887c10d178d31761058c5ca21b2df40858ba8a217081c5c64f9983b2074c15b4731826a1cc47cc510980a60ea41ce510787820f52882c00714e5440e1038082a20304345d24a058416281287ac29f21e943fe1038ae0a1fb082c5d150fb81922df285dd0bb19a543e65d48111178d43de0838732a14312dc85050f5853a0972879c3af076235fa309c22b0a9a184c72344958be61252772c3c11dc93dde1158f76a1e30eec23550ef878a2d42842c3c71ebe421404b4f698e023da2876ce7f010143ae1e390dea1d30f3c7784d8b896e362a62ec20718b9439e07f9023010143961038c76a1c7081c610416582b605947784a05840e2812842c48f2109438630b854aa1bf23b486ecebf0e75436e37f8f92a1b3042c5d550d7827a3ada86ac3350ac50ce607c80f506720542697cd2f1745434612990d0a0471a4481150d384fe0a0c0d450d184aa0ada867c10b13b1433667585551e61432e08689dea19303e405585a0a18f073c76950c58d1a36ca545ca8b0101430e0648ef0a183020c34887010d1e338c1e385cf115e057c7af50bf897236e285ec223023a34f431150bb8dd21a3a69ccd39010142e616b8f23001a038a85bc36104dd42d61e387010dfe1c0c3488ce305a636c445781571b6542ce1b08272a1631a743489078a15f04540be50ad825e061a601c111020a300a702ce051e3221ec2c78640a15711041df5081a102021a145c22305151ce61af8738a15304cc2ee50a7905205ec40b4ef180823bc22b2c5c10ac942960888bcaa1471dcc4ea50a1885e1c72846c35f2119427e1ca8412a13b014c677509b8b7e170433c5099841e1dca059c1870166060a84bc6e919a5425612786fb8df6020a849c43f01f5424626483dea0eb020c34b868f0d06338c83a508f8d3e1bb46695075a0ea0262846c22304ed422e0888ae4a11309543198564a10f04cc11f8868a10b04cc0c0508385ae04140fb8e08a10303f40c1507f853e0352745c435023a11a2744c4b71d11103e2078e8aa0fb03fc0b5504f85ae07da7bcc117209d3a1607f8f791d0941ee21a80fa9d0b03fc7424f3b9e76112a83cc20f010541de07f8b7ca0eb00247554d31897610bc6984f1d85ae3c72839c5f50212112a037c035019e01ba838c6e90e0930fe1a48c3ea0df) (ReplayFast.packedGroup 6 0x415a190c2231ee90af619082bc89d313a47924149829234c2146d061051937361018dcc8de7147c3799038a1bf17841df4cf7805e33da861ce7f1df5430607e8e90a13b08946dc508587e21a6283fc5b307f141ee09f842d093223ca83ac04d0c6238d62b1855f047e13dc71a4d51878e3542005c3cf19c61a9c0058e6aa0cb12f45d350038d22400a643c20f0402321a619c001000a30ca6e7cdcf070d3cee31986769e4b0634270c4fb09c13c2e305904919d13b562cd84f49d8f08cc2a34829894a20a275ec33f04ad33c62af833f1b11018e01780470192018c67890c69d2f166c2c883f89b2f17e46cb4e4f874a3502716c02d2185361e6c386a09be3117c81745cf805a083c2e74def841e42526f1c409055a0b8246bc0bf01f522f61cd88eb1bed007e00c801e91771b9c7b048518e3a1a3a010c13f11e5006e010801b00e520c6198833d0309191e418864b0ca2191c46b441f917a22ec20f88509b7f0aa42cf840884d3091413487e08abb15740e091408d3337d40868e970e26000434c8ef89b73404c1d380531d96253a539ca731bde40126bfc11b1b91359e08d8e529aa312641ea8ed519a533a63058e4e934b00dc34483830b66135c27a499d8432091483a499b80fa0efa4c8c2351ead263e77483be931b014c1cf901500e5262e1d58fb89313005402b8e01070926161d58f86930700b434880ba92fb13046dc497b886e10e41dd86311e2a151c2af86051d7925e603d902f12ef359c7884975846a25ce3068f14929f404c6ea8e40929b041c6d8494b805a021a26ec1191f7906fe0df84dd0a09251609a8eb6927f021434b86950ce2342449ecdbf0a7523ce1e783fd1be23d8246cc5a91d41235627890108cc3041456e464f91aa193c468865111e5193e327866111b1235632e865b0c962352270c52709c124e6158907e926f419434e49319d36404a497c42f1aa111ee23d83be924b13c401e81ac87d7182c78a40bb820e0202056c3eb017602b2490c0391e151b360208ce88d631ac43668d7e92330e9c84e49158af20a02488c00519e924161e3873a92073b8475348fd823e3e72444c11722891cde2928f1085030a044b542858226395a140c73712620cb414088fd0082073c14287eb840e38ca142c7eb050920b63b98693102f0b4c3654285850223f4712895285030a0414282830b0e260a142ce0b22c22482140c28111f90a0e153829b229a0a0c11381e6850345542c3802d00820f1c0498281050a38cc3b985cf038a1a3c34880c50ae2160c1418ce30e02263c4c889830132025c2928369047e04cc842856301fa18c44c587331ffa25cc83d8988865b165414d88170ba2167415383a70a0a0cb4444882d0a1a1ffa444c50b0a2a1ff241bc25d04d90cb61d3859f05521e4c035806d065a441240bc7370b3a1654153829b0eb63744282881f0a1617444104283850609fc27881ae900f0fe446147eb9c16246a39bc03b123600f44a789310056081c041869305a61cdc3f4c0410d951cde01b88fc8da31c0437f869119c61cda134c6d104d11dee02087e08e9b00cc803453399b6416a0afc53302be055c444453390ca056c41b42f3900e202c17888168127161c0494095807608cc8a6409392a6253404a809281c701ec299409392620f1c0718093026a03fc81081658e023c9437f409381c6024c1bb804d02ca1d343e9890305e624423a6c16501c6408c3a6808501fa38b2179c3c705020a1471680fd010a1a3c34a8ce31a12025c73581330e6203ec3f4915882cb038c0fd8165041e2444892898c82cb0f1c01690b521be0f540b28db08127038c04982f312fe240a179c09301c638b407e877b0d1e338c179820f0fa623f23f4c42709563cea3e9c02d21810bce48880411bc639ac09982f28ef703f46d888fc8127038c049868f0e9a01f471680fd01020214015803103f6374489289848e9b25f47878973224a088c0fd877b12e91cc6140828520f5024e67183c70126025c73581330af20bce140828512fa452c4d24093807e024c4be807d2209024e01f80090d8a038c15282a9220a01f40a5820f1d56024c3a540e381c6246c03d82f30e9a1f4c763807b0066374467183c705020a1404b8e6b02661cc44bb914b13391cc61e38ce3012e04cc735807b006637443f484ab06ee1fac4be87310e021c340b3851d1a1e07ec11489750bea44ac29d88fb87e2138c46147eb85020a1407d842708761a9c28e89a48fd3266c026897b1d6d1f4e3a683c70fa61fa402088fc8fd3338c1408285012e39ac099893c8fa7038c4a5474d85e61bfc6aa8964856f0a9c152829b05520ada398cd5512f11c46114812a85e7246c49f80e3878e038c17989290d5b1cc437f8d5485e70a9415480db02960bca299c0331ba10bce4b5807b026a0f1c141828505e600cc3a68029007e025c34e89650e1a0f1c255810308561b5c299844a85e7259417988fc862b1bfc81042f3878e04d4457869d0e1a0104255810308563784225800f0a661b5a071c2a50552036c0a5891b1e56454409a8314812b25344a982a505520a0413f871122ae036c0a580e312320f1c09a86ad0fa608ac30b831d062e03f41a18361125e12d404a816d047e1acc1798ce322bd1f4e49282d706291ab609a80db1252040c09487d281c7439c07180ff0d5a23ec6d886910e02)))) (q (q (ReplayFast.packedGroup 6 0x29728cfcc5f040a2a7a2dfc5bf0b8219d2123c247049e2c927eec2a10562079a78ec1ff1e3937460918dd09dc308ac7ee472789723b821e5c3770795025604a8726a33b014c1ce51818756460283ac3cd20e94276116909c925f12e449744818682120286ac33121a9096e1a0825a8b9b0a6c2ca85cca33704f47325199879a267285cc6ab0d8e42e28cbc6032015433667186e9219918ae016862a8acf170c15782b30b82159a8cac6dd0dfd0c5636e83149bb307246ec515383a2454a8c9c11f011546461e68e64a1d310e487446c384121b0a6b6c2a11ad9463e1f383f8a31b01f421a8d06a05b164c81647658eca051c39e5101893a0392862ce610811411e81c8ab894bf160c5cf441d883a297c085810f14c9385e0e08d330abd18de1558505067d141e75d838489b7141428384db0c6e158a460c3cf08523732210c705218a1bc220ed04714b1106e20d841d08422302558c20f177d2a1614e829f05360a8c1508e1694bf2a148808a5f15612a168238a84a0c701f40279062a3170e9c28251899d2e37528c3c46306a911a621784689f1b29944ef8b971f1a2ec271dc3271c7507062af81c10ac54616278854694bf043c52f4cdb8062086c041499d843209144ce851d000a00040fa8cdb0fc1460e1558150a30300dc1c1517f846215327f0c23106893b2e24c8f389ba3131c7f043bd9c820fd41fb901300a60e9c01b83bd086645e46e88ecb0b4145f66888ff7071125f61b1897ca2f7020c34887011e95237e1fe88de9d4b35d475251798b8a170c1cd500da01a3c7a8bbc5c90936108a6b0cd751ac1454630b91509d773aec6835175885e12e44978464a2e70b0416481aea2e3072401791528f0b176c3c2516f85560a740f34d69840e35a28b6c33302a13f9e2928d649dc310bc7f34d55878e025c7708d549def00bc77b4447892610a42234e95849e082474a4eab8a320f1c107824f0df600140008df11d55263601b898ca1c73ba470a4fe9a1c63fa28b5c0d9118545a621c862f0915459e21b83bea2cb0ffc2674ddb83a21fd2387c7050e1e376a8b1c05709fe0e7a8b0c5af22b30f941fc5153808223b42fc8cfe9fe7128c23040b18162034a7cec3610ce9116622f845908c6358a7ccc525207938ae0188e2b1cb51c4668a87111b913d0610f87729c6f0fdc7f9495da02213544a7491589c64102030c0471fea0182488c20112223e22053c0a71f311ee619a8d888ecb10e424345ab8b5638da060c0c11e8106e60dc81988e4f39542788e071dd2118c7fc459d824a3e72239c49b08e511f61b4897c889710a4248844a8797147c1e5847c8a17093c01882070df501661968058889b18c43dc41e58bda113202cc915054e0aa47be80590b3a14142ca829b0ba2079439387650a161d9a48dc2071059245648a895c83cb167415385050b2a0a6c2e8803d03ca227c1d6859f87560a9c14d803d06fa07948ac44f589ea246c2ca859f0076257470586e10116454c1ee845f07f1454e2ce859522a513d62ce859501260a04298891b00f21b8427a515f9ede020a8acc59d0b2a0a9c14d83a50ba237ee28288948de70ddc1e586f2900f390c66d8dfa8e2b1c543b944f589ea201a8abc4972039200e1248802a2ab0c4c0c351198bea1e4283bc3a50d9d37c666d8f46988314c4140895c911b1b1c6ee480d9cae31041d58df0900f16542cf88069013047c6e4453390120ba440640e1848a14cc6ff40138026038479146b789da1ada028c05100e5220e446851511052f86107907722322f828a8d0f11fad453619a863ca29718ec8a58a64955b2ab42f78aa8a29729640818a56a1c7083c8714fe99fd22a028a2c9b3039e2a4a852cbcb020e29b2445c88b1119420e5d481ff15511bf624c86fc9a6f082c84143a380ae0e8a3bfc77f0f0610443c0418b831606b245ccd371172297a6f7c3d10a3237ba5edcbdb174523d62df85c10ce5175e2eb877c9117220c287888a917334dc52b810914c922d68528a6c912b22d445c889511e944d611085f5127d44c62e488a0a24b00e404550b5805a42d21ecc3a51f06117c1ec50c3805a430a879c13d092e10a447950e98a5a0efa79cc03108c114f6774853d11851a9e67186a7012e109c79c50e7827a43a2672cce51cd5431e1e68f6120ea0fec1dd80bca0df42843424e35809a0f3471a4d658b9634442d285448bbf3bec0868d648123149408d8435045a02442ef8548a0bb0f0483a8f518b062eb2691cdbd1ea216842db81b080bb00bc02e4c3185ae40dc0c48c311e4529ce66d81f281cb0f240724717893a10b409b83c920ba29cc38b800720dd163e2c78d2291a713640c748c991920ba4469459b8b36165c220493d8e1a059c49e4063839e018a855c02f218d22de1e4913089bf063c2cd859709be42aa44bcf1904e9225628688b68aa7093c44b8553112922d628a850b0a2222d22fbc5f716110e663298029073203042064e81827e3d3235bcebb1d011aa63548135000605ac35b8e588d5b0f1c35650618ac6157c0e085049b9700b46e5479b86660db2132c2091b85098e1ca850705621cf2130c26304ca09843cd42638f32098c3ce5057975231741048a94a05301347b2cf651dc239aa6ecc377008e376267cc02f19f13dd601b83a700a601d2643c20b190d0a0e01e82829e4b01f48144d3182aa) (q (ReplayFast.packedGroup 6 0x9044f180331cae29146878aef01fa2ea40fd8f8084832bbc1e089450d3a1a7c35582d30dda396c7db8583171a2f4c5ea8fc91c962ea481b8bcc83ef382c072c5871736161c01d801313222e44033807b096203945cc8737032715c45ce411f811a2e6a033c013071601e404940138b0e004c0338711172d004e2bc801300b6019c8838587172d004e0c98dc901fa1b8401d8fab023e019c1e0837716ca277c5d28b89008e00bc1dc80130afa109c21686eb0ad62f2c5e28f211792130477e4193823e019c782411f8076019c08f8ea3178d047e0338b6500ce00ec4b18967172e277c5e3811f174a0b5c0ff8dc9011a03f45c48189005e072467c8dd90d0e1a1405080a30d7a1b1c0fb819303f2090c1208287051206ce29185210365019e82c8711215241648d683c106ee10ac0338eb11e65019e6e480fd1a2a07ec01d8fab00f62ea41e58ba908562f4c57791bd00ce2f345ea84c121d20da422650a99c16416208fc11f228d0a3e14e828ea0b30f041bb90a90b0e2d7c0468fc1173641645c851ad8af22da2854d0a9234b161c5714fff90123ffa854c3c1071642a48d28092a15346b4019858716be372407e91bd173215e485451bda37a3ff28d6c579009a15c42c38b8313ae2e6c5ce86cb0a4a3fd28d2c7290dfe338c3568ceb048a2d7a314c04d0c51441e5e38f2d13bd43366a889e0a15310ac5cd8ae311fa343c5c891a503f60f2c0338b9d09522e7a7c0c135128a3dae16b8c4d0d39039e09a82d70202039a76cc1891db13d8e02386cb0d0e1af48554c798d9631e26e2c1331b8939de73b8ffc879704241e5480f86e20d2c4074f238e3a33ac79884d3047e13dc7864e7b887639ea782c581172d3b9647d912a9cf33efc5d44d919d66299a15ac2b5055e052c3b74d059d662a6a245c48b1bfd313635586c701cd309609a8b689843149470a4c1f9e5a279258ac13516d522363b58ee8869726045cf834b17211b9e10e85f5021e24f22ded1d10919004e0c482090a3a1b1c00986d68b771c0437f86c719c63c8c75b82d52151122e0fe8245111a1a721c6c5bb0b7a0e3205ec63120ea0eec05e848b07f604cc79086e71d6d23c6478876a9207240c7b54b098a4a293436e8f650dfe2b2488384a9096a2b3a547c4ed22b11f2e26987ca93030d1c6c8483b91de34141df409381262dd20c8c03703b620ea049c5791302471404981910c5e397456f8a8f07823544624842f16123d7c7c9848f189e1c748ba892f20ea1a3c3078f05175203f41058084961339745478d51189210bc37f871d0972160c6274a8f8af20f4c6218d512002312437f8ce30dd23adc7b0813307f61b741dd8e790ca920ee1138e0709e20fd4774854b0bfe06aa300c223216d06468ec8e5d0af22a3a049d1c514b2024c300804d23ae15e46104093a38a26040c88a59012620ec02691d70a4a0f046a88c1f09521b7486d8c24907714941e08b07006220ec81e8b09043611842c18b1502be385241dc031040e474a300c579162103ae11586011e29024e8ec91cd0062024c075883b043e15c4626483b81061a3c8668579189903ae7728b10812747648e691ad1f02473401883c10126476c075808309c61a3c3488f63219a1c047c9883a9f0300c47c0820723bb0f047f951ad8ae22c4a075d1db01061a5c34786c10dd203ac8d68ed2a3b7081c8e651d98ae22a428ebc031078206241038ed70105475624c8460a32b465480051d387823fcc58751d18c62134c38e51cf8bb61102241c4831b1147362b88c2286230c4405d49118d221b1c48851cb847e34da8e4c2051b8518a63148e1ea38f091400651c5832226042bc80331d462df272fc11b0156397a010c42d00411be68478dfe81d73edc611400d85ae10b409f86f90d3a1aac363800d01d5470e74b8388a38337fc8dfcce30dfe40028dec7330dfd12a6292907480cf17cc25480671ebd003600681f2a37317a417146b1802241620c8c19113a50f2e28f842b05ae1ac41e541918af2064289bc60f22e93b962b58b129c97011c2178787097202f409983fb012e1b9c79045658b861592522c2291ead064689b819116ea3b947258ee5226e2dd48dc8a451cb644cc3428a912377149436e4e4b951e3fa472551b9840e392a772cee516f911c62388f20a26f15e489b4df1805a37c289bcb6f00b60f4c6d18b7c9f0315c46224e799cf21232781c3350cce3c4a772ce0b130137c677290789baf10c41fa8f809b3310bc78149818b0e2dc241dc98121c63142344c4f10a9918be2b88b7e86cb04446cc427b849e37c46e141ab835a06ac0c685b70b4106ee13d827d0cf905860dd8d3282bf123c29882810c16139c27688f51aea11941fa8e9b02be12c424c8b7b06d219dc3168571179d057e47a913706ca18bc2e8867282bb375c344415982be05840ae81591075360e2d98d82a36f44247d89011230240546938f74a36b0fc41c351b39562298a86fc45f08ba0c7a6f0c04d079a37840018e668c830aac8b186409b13362486f863c9b4b0ddc2148da4a36304fc24d88f29c2303fc70851afa02246248c04e119c2225128d6c50d1e6126261d2839d13120e6a8d5cdd5070946a61b1867a80c300b4030519b821a466a872d0e5159506de0db85609ad70a846b551a782022daa8d2cb5f172204245cb51a38232451a8d0ca690406) (ReplayFast.packedGroup 6 0x3d945334a4d885e366425c860f0b8a358a18acb5d0a4a0c544114a4786e21d624d5c525125b13c4353c23121c116f65558013125a16f42bc8aca8b7b208c5ae804d00263d94533882302aa2d741e087290dfe1ba479884f71ec20fec6718ceb047e01343568013125a0f4c1bb8f0d0b7a134c21d86a70a3a29f24b1c43b0b7924b64968b5d009a208c0098b08925b208c1e087290dfe46ec5ae49238876341a3d4c5790f51208e2bc882315560f2c0098e5d14d1208e2bc8822920736ac01e838920d23b9a411c0130502208c2c38aa89047208c555838b01260f2c0098e390b0e248c5938a5e904f18d471a48238026209c411801323822972413c0130b0e291a411c58715491e2e21590728cab045416e80f6892b0fd4703447180323d9a226c60b098e0da433b8633006e2c9c39543cb889a12541e5444d892a004c226857922661e2c23888270caa2b5c5688acb11761ea232ac44d1cb61a14671878b19d608fc1e086e91f1e13dc8a7844d22661254009911d0026113472d9133092a11c45698827159a1a14671878b1d6e04cc1e086e91e420fec25c860b0caa15242a284e31045209e2268fef1cb5208e22681fb1ec511c62268e5b0d0a1e2c1e082d30e0611c41ea478b889a0f0472d86850dd23c841fd82d30e061254009878b0e0a3cbc2c18a4f149a366452a47a98b062b623c5c44d226612540098a52889b0f04481844d09460f5437f878b0a4a1b744b1478b889a0f0425183d50dfe1ba44b18fb70026125453544819ea622b44118826889b240c24a801307a60e2c22689b9075a12042b889bf0f1626ec39b84a9002e27048be85c90f691e2e6a88481889a125400989aa889b240c4b1844d092a004c2b88acd0b062b3c2548d511591113624a8013071611345a58525207a160c496809309622cac39b8e63095229fc5d68e35026a0b5c39a86350f5212043c54b2b871624b40498eb3092a2d82496c44d1696160c292903d0a620a0424a80131aa224b439b8e630952052453f8b2b175924b601b892d15aa182c5938369098e3cec3954b278c1630842638b2696971254555c01314e315c4535444d8a620a0424a8013071615c42c3858312462aac5cf84a918422a9c27684e71d6641ec6ba8093089a29c2598cd0114b92c9e27684e706f23e2a4b1c013092a2902481c579120522ee3c38d9902660fec45d8eb69207004c24a8a688ce707ec04244959662258c2928673232a12522dec6e91ec20fec6718eb7026616f224ac495078219cc5938b3112c614944818c7509521b7486d8c7a92072cc44b18525120619cc24a83c1207a2d2c2548e6320ba1b74105868f0dfe02147c9810517d52d2e59384951715258e2b88962966312542bc8b8c964f35443394963892a2e3a481c4950e33161c5c1467395c2125648189630ce61c645fa8b27040e149401884950b062d345a382431dc2398c11f8b2f1a6e2c02593cbf5128f15c45a547198ce6161c5fa8b268ce7258c018838b0ce6251c5fa8b3101261c642c18c1e9663251c01882070a4a40f41e08461092a160c4e78bad16a61cdc7318149160a2cae6908278939f057c61049478716273c5fa894693d3182c263904911ea3bac2a449478b0615c42bc82810062251c0fd821b16622cac0918f0a928f0f042308495128e2d644f48b50965715c45ac467392c6161c018838b12ce19cc0498583173e0fac0fd87188ce715e414085870b062e7c3058c21098e13b427388f51aea11941b3c3f51d3618b4339867706ce17424b3c5870325258e2bc896317ea2d224b1cb2b0b0633e45fa80310716259c2bc803100262d5c6cf8963169d367e1b484c70c621c9c11e8d559e323b8a67cc5710af22f4a595c5870af22fd45954c1f83f6086c5fbc52507d640f45d64bf5809a475a5f9d00d08d511c667186e908e23ada5b0c01314cd2d760098a4094e708ac7934903840e240a4f4c15f21c63b6a4e7c093040e00c438c49678126081c38cc3c10e31258e1038494920700c48ee4523802629aa290c03109463f6a24ac3c123a9113608b8ce88727013467186e901323adc11f81330ac20e4c6cf43cb8026296a1dcc1110929090e2928876823f138c8da40e59aa228da009c0e51afe004a072c0e50dc215e40728587023d09062c38b9a824309140c482d714e503960728aeb01ca15e4090824104863cb4577424387820e2c009806701261ca438182d31cb600ec75189ce848303948d2412195c203962bc8121048203941218bc92266441a121c12101ca2e5c6808bc881cb048400980e50486398c5e242438af204845e340e587160394814809284832e24090c57907160394049804d00260f046aa87291eca15c437f86e91ec2048477b82410486307c5e942438716024c09983fb02423bdc1e982431e5a398c4f042439cf62f32120c6ff19c633ac2b88241048a2e72120c6ff19c633ac1228b9b03ef398c5cc41218ae22e3c5c68e6317150396009806782263722009c57900261b84090401381ca019c0098b5d22662daa009c06716d204840728067002608b42928d031fae138c5ae8b61040a3d8a090c0670b0e2d7a072c0e502423cb40338b688243019c4e840e58026161c03380e517ea161c00980670716024c03d8af920522fcc39b890317ed03963d8812113d2394c4f940678af207dc07280670026))) (q (q (ReplayFast.packedGroup 6 0x2c3458e8b410062236c81b406f80262ba40098a6300262e8c08290fd177a18a439980031c110036006808d00dd07ce1b887ec8213042453b406f80de0592006c12100262ba40098b9500de004c0068e6303e61be42eb41f39cc6004c5de81f30ffe004c7598a8883e710d41e68013050a045c6748a99158e0ff424d818903fa37fc24582450d3a1a841db86c70e3611d40f9813305aa3de2006c06f00261494006821100f63c445de80130b3a16ec5d145d79452389463645bb802616ec254c1ff095116ee2dd81fd238d16ee00987e08423004c54c8e25136d0036037801302ca1ec401989911746084410a8eb70d421c6c0ff84a9091609141db800d200a2d6a108c01300de059401989911746149403d8f110f6231b46028c3d04221b5c09a81011ed512a68e38be6842b04f46a5406f80260e2c09085bb00de08542eb8b4107fa12a22ebc0130df22ef2254ce0709e22f7c6108ff710a220921c6c10516c508561c685bb00de085218ac04d0f5108560098bbd0026425c34785d680df0c542dd87b5024201fc009838b0a4a3c440a48fa91cc212ec5d18215095208dc703892f1fee34845d1801d0ebe1d5c03787671af60db432f467d89c63082254c5250ea23c4220ac3fd0b92209218ac67d024212a4009838b0a4a381c2788bdf18421a9c7fb84d1062a0dc440a8811082a204a33ec1210952004c1c585251e22381c278892f0d4e0c5452344a9802622142548c6d0cfa2c72254c5bb00262ba410984a8910b01fc2dd812100260e2c2928f11002e08043a882370c2e45d48be876710a212a42e48c72895300c425448518b922d1241dc23707d51ed6009883b17290ece1d987b49077004c4ee8e21107519a67ee86689077004c1c58da3170d208e874883a8fc338944f64121802604845dd47a9a11e387a39cc0bb1df22d6a33eceb318350486090838d0cfa16ec72e85250e72004c5c38b63006202ec36e868e8e7304841c6867d0b76398c72e8013170e2ef401882072176020a33ec0130cfa382c53146d7809a004c7358945180919f609085bb80262e52090c12100262eea090c67d0b760e3400987a9009a0f3400987390dae2e8c0ff87ff16c604843f047ff850a398c0098b771d662ef23d4c7391c4a277239cc013170d1b5e00989750b0a2f0a33ec38d0b76059402683cd00261f8434e86910baf39445c345bb811a0e34009816503762e8c0888e1283cb07942a244df9b2a252a1f6c44109be0fb40144589837616066f58e068afb04b42eb45758bb2199430e42678e9e099c3ac44a9839601341e687e10d3a1a7c35e86ed22223b4a1f0cebd0ac10f2e21e832911860f067bd8544815f08cc057438d80262ba2194c07d1d3a0efa18acba3069630fc61442bf835e06fc44a41b5836a230a0f8c8850a22221a0f7c7fb0a221ffa074c0e91426072c50441b5a2c215120b2c01314c503a60e881cf18a903960e8914481bf0a6c15381e721a502f61558d33067d02be2788d028027004c0728df1036a03a4072816501be0f0405783d5091e06d42c184a9017a2f520b2c3cb02ca0f4c89e8aee837714943d440e98ae22f4a072c1bb01ca07bc00981651d562792072c0e50afa03a40f7816513ce22ec86640e9857e1c0434880e503de059400983c106ee277c074820f0a3a41e44e880851cee001407e85bb13c103961e580e51cba1ce2072c0e502ca0c52072c16513ae16040f883cb02ca0f4c1c580e51b462862072c1650796162407284f11842279a072c1ef02ca28f445d80e4862b27942ba89d683e307c415fc1ef02ca40044ef41f183de1bfc67181651bfe275a0f7c165138503a63558691020e10ac76680bb010a07c400180e883d713c418a41bb82ca278c0dac3cb1c7205941e9838b0759037e009804707821a3c34986e905a63b42057c0130ee636c4016804707820ddc38086ff0e06338c37481bb05a633ac75b838d1e421d4c02f81b5015e0ca415f81ef03d61b5c33e83e101be029239cc16513c509062c38a1482cb15e40b241f78be236120b2c57103ee09045e981f70482059457784a911761ca62c18bd482cb0e2c00981f7048205948878093079643e40ed908c82cb07dc1208bd30e520f2c0fb824103b60e2c0b2809315de1ce45d480130952082c21784bb10a2021239cd08d0795059639483cb03ee09040ed801315de0594810882317510596140801307960f044b6902102ca04cc09a802716d11ca61e581f70482076c1c587290126004c1e58bc715de400438086ff0d22338c0428ceb041608fc39c8ba89047082c722472983ee0904577804d00263d940fb815504820f041e98bc7179a37843948b6912c61bfa120c3cb044e076c01a8e5d071607a474184f1058e22520fbc1f7048112a66a88bcc83ef46940fb8587173907de1e58e0709e200d40098525104612a4610917d0b0e2e445cf888f020a2d7c6a881f6911f1514231845d0b9212bc44744a99046004c2c38b91095204440828bf11aa2398c64b44a98b0e29f46a88c970952297a53ec5250796004c8c281fb20060212411c52507961ea611891848b7b04345e445238a4a1512240c4cb0dc61202009c57100250c5630b917e8027148c411801316ba013418a8a7c804f10d401e8223023a42f431180f709d6009c05582dd1a450c562de8b5d062a004c45d87a894fb) (ReplayFast.packedGroup 6 0x3fb447641e1815226b20a7c587015200342928a61029e02a40068a6103c200c4188800d086e2b9a223c0410fd50c4600689eb062227220a7ca1f166a053c64541e1889600340f08031040e398c04187971fd510de10380411059055e020919a829f01040e78e330b06086c6578ee1193903ae2498fda81872c7463684a918a902a606180eb015201ec1de8d068153030c21b805301520e9c0a7839d05361b94290414f829e03ac283844714c504b67b686ba81d7030c07580e3094103ae0ab812d00b203aa096c0c31c82014c1d3839d07c645e480980a90b4604b42908d27065a1d2435b45219bca030a0abc52502ae030a1d1c6951a121e5434786f5021a04f41e783a31be9055e03e8053220a055c1df4507829e02a45bb44b58d6a1acc3558ce31e6d053e0a785310502030c250c07b006612841d391790a0d1286292807b077e3cb40298e41074e0f942dd839c82af404c1d391791d39053e250814f0152055c56f44a1829e2902223d18d01521cdc0758bf9072510560038e6482af02a40618415231a14c414080eb17f2111a0a7c0c3082a053c39b83a70eb5053e05480c3082a46340a6814f02ae14c414080ea82af111c0298e41074e0ef41fa839d1a0e06843c781570ee9111e8c683bd096a341a0a7c4a1088e030c20a918d01522d6c298828101d6053c39b918d096b0e9c093877c894302a45b78447018610548c680a916b614c414084a1020a03ac5b944a18b0e00c4040868f0d221ccc3808c2b1ebe160c809815f1895111e0548a58882b14c414080eb0186105429882810152149401b83a71cc245e42d1812d0e92141a20ac415018602a42668d31074e1ecc22344158a620a0420a80eb8186014c7209013074e139c1ce916322f2360c0758de519e61d1220ac4370152030c20a85310502149401b83a71cc245e42838a6f025a1d2220ac5310502149448f9013074e10542be8eba89170f1c29044478a4a39048098a8f077d10de06180531c820e9c1ce8d271bc910561949012880312d42508cb487d30d2c3ee41e180fa248c65440c3801a2ebc06181e08543161c59141e1801a0782061c0a9001a3cb415083e91f3208ac0618c61156a2fec61a8ca10062041c253842b1be617b478a40c38126100420a82070185105658d8be50d5a318a061c03101061a543488d090e02408c57e8b351e96041c2158583006e2cdc0618b3c8803292c53a86ad156d0fa61508f2d015200340f283e918c22ccc55a8ba317f630d45ed8031010e1a5c347868319be039a1f4c0a90126003479682a103ca2e145308bf9010a1a44380812700b200dc1f484010e921cda1f4cae7078e0fa423a83b685430a84054800d170a2ebc796800d082a081c530441581263e64796800d0a4a398477087971a623ce42c18abe87db103c80e41e583ca2a5c1058c5a87d334c479c8aaf156e2ae40879001088e04f437f87070dea1ae41d1c40f22ad0a860068baf001a3cb42928e61086d07961039120815302a43d881e501c6122a130c3ed08820fa41d141e5801a2ebc00680a91e5a07862c38b92815302a40f283a700a639041de839d22c645e41fa8d07082a0a847d48149046e198412b89310536254c0f082608cc317fc11b8f14882b0cb406641e5815200dc00684150cc232244cb899906ce0792330c6610b0e264a330c0370a620a041b3865b8b06161c5cf444d9e9632d21b3cc21164e131c30584ed06ce0e0a20ac0a9001a0cb45d78525006e298420a8737097623bc3af844d22fa1d9c32d8bb8882b1e5c20a8987133e00c432fc20723a9105622684150b0631a220ac525207a1052054c0a90c530e9c0298e4120260e742768ea08b77458c150cd271eea078415084088917404c72083a700a60e74273917901b2360a054c0a9001a2eba0f2c585194d030e29286311c2e07941c440a9801a02a406185871915030e00680a90916030c2c38c528187030c73180310b0e2c8c5f6831186224002245c0a9091600342dd8c53163631947a582010e021a4437f8ce30d8e175e61980828b7700343cb85208917003405480c38b0e2a8a054c0a9001a0cb45d783a722f20332054c32d0152398c2928037076e00745428475045603ac5398ded0186340a23ac12f11721d221dbc52511de0efc75d83b681530cb4292800d11de033421b832d0a4a3b8405484cb0dc61d7a225c031040e45ea21bca61170a10565d08cdb0d221c04200cf4b176502a611580eb14e640ac681825303be234c054435984aa18cc1ac8896878314944bd83be828f40d482540a984aa00dc05440c389ce094c12a8525104623bc011801d21a23a6c67081470802030a054d0d11d3636840548028876f10dc1e083888423198457241218c1a25f2037c42d23610036006806f00f6004c29281211de640f4788809117462ba400982110d3a1aac5bb8bbd206e2d8a037c00d1cba0034292806f207a0482108ceb7042a004c36b8c3c80df01bc09041658896289a037c16500de01f42928f1100260edc87e8d2f15d2004c108804d0026338c5bb8e6b17790ede037838b086a045c67481410a4a01f47888013081a35945de84151785084634782d5010d01be0098b63024214940378f1100262e8c531810504220e4e09387488423004c5d1810521fa0b54108808685ab00c45c342118d1e2ba41e6839283fb)) (q (ReplayFast.packedGroup 6 0x30f2051c52511de028c3a78c2109ce0902051cba3043600c408280870d1e2e8c29282d7209e08fc7628bc30e6a35942e48898814302840758a62814302a405081e301d603a42928031025a06cc09b8a27142627b4109810701761fcc3ea869706261b040514137806204dc59f8c91042606241228dfd010504de018816504261dcc34982d3026d05965f781070b6a2c92096c525015202840f180eb01d21d3c1df8165121224340964165815202840f180eb01d206cc103803101061a4c16985250e9e0efc01880eb11de065c2c28165134204b6194812c82cb1a5c360803102c904b63fd852503de151428485a5025a1ff20d9c0a10152078c07580e9040e08dc3f9419791da2c920b2c5250c1a028e8948544814303ac53180eb015207941038a27139600c429288ef00b2020c34b868f0d821a0c66f8165145239844f6828709c63aec89481c7039a06240cb80a1174608ac3a840a1831227b4483890b00620a246be8fa51a6e07e405080a3049a06ca143c1070062020c34a8d090d1e337c34b86df0d06241c485825f0a4a340c2a2822b0bda2e8c7d28d3705fa0b5c82680e70142092c14382fb094a0c8a0b2c6951a121a3c513816521ee27b20b2ca270a4a23bc02c83291a06151411585ed174604440b241e5840e03ac0f242438d260b4c47641e58062020c34982d3039e04de4768ae8825b13ec21f40eb801a04b45c2812d14b604b405489d5025a03ac09b852511de161c58b84ff0a620a043e9865b032a305a09bc53105021494477813703f60fac78a8d030c2217fc0a784e71d3609046ba83f50046005c1c183ef072a0cfc7ef41378a4a23bc29882810ee61a44380814f026e3d7c2c189cf1e9631fa09bd18d0a620a0457b8b1f1516160c5838195164104b6054800d025a04dc0f2858714210796054812d001a04dc4da80eb1f3207947cc8a1b0062090c8218461139e127a121c5251cc227ac69b823f0b06090c51243058e6e08dc3cc42418a4a341c71481e189da35d20a7cf990a4a053a09bc12d03c203ac8c6812d0a620a04054813708960d9c39b842f0eb610dc7d482b50c2e1cdc011842f0a4a09047eb837909da139c235815b060a17aa21bc207046e1d421b3c587142d04de01880eb025a14c414080a91f320d9c502917b026d0d9e29288ef029f1cdc2178241086e008c7ec84ed09ce056c2ff85ea826f3e644e68a05078e11842c189cf147104b6096800d029e2982096c12d01d6053c09b4195984213b427383671aea005c68341378a4a23bc1e1918d005e14c414081cf026e160c52a8e8114fd04de237918d184213b42738d751a0e005c1b3814d1a9e1d2c09b8a8c825b053c07580a9025a078c072874f0e6e2a9c7128a4e825b00bc29882811f32073c09683c7008200bc476868519c6026411f843714cd04b68c68a4f1492290c12084370312081416b84e3047e04b40ca4447840e1dca0a7c14f01d6003425084e1088d13fe0fd83eb0cb513861e1802f1f3207948ea44a1829e03ac054800d0942078c0e7874f0e6e161c64644a1829e00bc075800d1f3207943b9869309270b4c0e788ed15cd053e075814f088f081c0e784470cfa196a0a7c14f09170f0c017865e829f14c4140814f0482138c0e78207088f38c4719443784821cdc011852511de3b142b0863509f613b40ad42418e6e0094011852511de151430885ff09c2056e21785a107fe0fd41f7414f9f322e9c66d869305a600bc0e788ed15d903ae05480eb13aa03ac5c480eb14b600b4075814f02b60f0c2498ffd1dfe118438086ff0d22338c6d880fd0222048410083c3005a11840fd846f162e305c7b886cd12e603146e2415b8b0e056c2928b1720023984380898317c5056e2c38c58829f00b407585310502053c1e184931ffa118438086ff0e0607ec3488ce305a62534875852511de2bdc1948d02829f03ac016815b029e128c12083c720020ebe23086ff0e0607ec67182d321d509062c18b20829f00b4121823f029e090c11f85251cc23b8457b8d371631056e0758b1f02b6160c63f415b878e14940168ee1174e082c7f9414fa37e2412090c587172103ae054843701d604840a78207145e0f0c765414f806209040a785831469053e2928e6113de090c770823f1a6e2872090c437089610dc0758031029e02a42928121078e01040e786cb0b6a3d3471985830d0a0b4c07e813303f6086c6718703120a3d7c11f848f02b6158427f83af0486196c6238bad06be14821d7c3af198e3b845d34121886e03ac09043af8b0e325a090c0310a4a0ebc5a38e6109622c042578b0f169a048412191cb165d0ebe5a383af0b062d321d7c4a1048503ae21b848b01d602a44e140eb886e073c0758447234903ae21b8031075e0f0c07543af839e10dc018814f015214941d7804111da38cc34281fb19c6241411f856109fe40c2290c1811e5209ba1d7c4370946148429288ef006214c414083af0176020c0fd8d0306522b721d7c52511de073c29882810d261a5434882d31a121c04365858307aa00241d7857d03f6086c78a8d030bda0ca48268b03160a048457d457d8062149466c84e31a06151411585ed211637ca290cadf039e00c47dd8ef88a0f04cc6b844a980620f1c7ed44a1847e081c01880830d2e1a0c6ee83b108c110de53281e114820c460e7802f078e) (ReplayFast.packedGroup 6 0x28429286a7037230840aa84e903aa067c45680ef048336ac6ba40efa31a34842988d070ece1d5c3ac8755057a0ba43b48bad1e2603ba0eac057025a02840dc8e23184236ac0e6c057014213a46ba85cb1a0e1d9c3a783530eb10486274829b058235d46838017024105ce1308d751a0e05cc1338b908373149447741b7917e21520cdc2310a4a066c2a440a180ae02841188525025a151a0cdd033036906568528b6c828f0d7c18b833b0bca0d7c0a340a180ae0234050417f80a6084c01a8075073a066c06081d482e71d5c3aa82f10ed1028602b84f1014103c600c9054816b45bc1648194814305cc02b80b5014206dc2ed858081df073432e8651105d02860db852501e204bc05080ef077d0286078812f014202d40bf88ad22de345c0db80570a4a152c292819f1cc206cc6c48647175903c605080b502fe22b468b81b700ae14c40dc86470e6a03c445c83e9048106e65d688b503721f743f3819f05ee1f62078c8ad22de345c02b80f101ee177478f8d89033e191c0d98bac83732eb445a87dd0fce0be43eb40f180ae14942a5916f1a2e067c68381b301e2120c5d681b90c92191a0dbc07d08e905fe0bf80b5115606da0bfc17f016a0aec0db417f814202d40bf8525050e04bc29182a1030a398426542a18a4a06a40a28f1305e50a1e050817f0a4a061c0be852319ae0bca0bfc41d02620baa05ac0b502e71b6402b40b582fe028429280b51a360b3c8b782a7032902d6050817f05a2149405a835b0a46199c0da40b580ae02840bf82d10a4a23bc27480b5025e05e40b9807d18820a8430282868543337433d86770b5618cc3168471222902d602b80a102fe0b4427485250a46181417281830352310415080b508ea208a172c66b036d0b4620e81310fc619a4172417f80ae1b64291817f025e01f4302852511de015c2748c41050d05fe168852301421494177818702fe199c179c1c11abe158a177c2d10a461494332866f0382158c0be80a11abd0b460508525083a04c462087e305d645bc0ca82d10a221f92175c7e305cb144c3ea42a18a4a23bc30285fb087e04dc86442899c72015a143c43f077d02b6056802884c31cd47f18d20849b05fc3cd818684831f6c3f287e7057a1f7211bc4390bd5084e2e2903e83fb1d8c288876683e314443d541ef83de0bbc17541ef900a0bd440541e583ca232446641e583ca0bdc17888ca83cb231417688c6839b20543258818836f07bc28a8513105506d60e082570ac506ce179853305da0bdc402410982122e8a0cacfdd032a079a0d4c341067a158a0caccd5036d05962d78d2a8213300c0848ac0825b13c402b40f5887e03d2090c025035103ae31884c10cf1039e0f885150a262242061c7830f0210643b640a980ae089c12a8ec5066a09ca050ce5d00af015c0068baf0142039c03d8d070866149479280a9046a049430b90e101860b94061829d065e215c18f40c3863a0c6c16088568153015c05489dd00ae2e8c05080e701d61494792807b0e6e030c07380a101d6015c0904091848a0242090cb951c4a2ba2075c0590365039e054805713ba048402b8b87014203ac02b80a901ce03a40f1807b1a0e46e402b8ba3025a38945ca412d82ca2bfa075c05901d60282048c041079e23b42fc809880af00340da8b850142015c2ce81b5015200344ed80a9001a028402b81b5012201ec39b802f025a073c2c38797191a2fb47408b22825b00340da80a100f6015c39b802f0152024421a811b039e161c6468b231f46024c6748a5e812301ec39b8ef3012208b478a8093029a0fac2008195144227ac4e4813f0259065601781cf032a3e8c57341c783fe471a0dac0a100f6341c29280570a620a040d98567086210cc01d8e9b0712115c2a241b380f6341c39b8525045a3c5447783eb1c4e13ec67841978bd20b8202bc0a11a2a028411680570e31048609080a080af02840908056829f17245cf4121846a345202bc0570242003405489da825b27ac50d82051a52224a090c0a10a620a040cb812d00f643a4731805701520034090814f0142003402b81970a620a0409682a0829f0b8c712814e825b149403d83bf21d208b4477812c832f015c00680e7032e322c7128b34832f00bc0cb8ffd09261c0a0cbcb371c4a32320cacb371dbe2ff20b2c2d70fed053e5f682d703c6073c3fb405780ae039c054858713ad04de39a8fe305c1015e050807b00ae14c4140803b076d04b61e0813680af02a405080e7025a00ec292807b1a0e06d427681e3029e015c1f0839722b240ba0a7c2610bc6176c2af81c10ac63a3c12b8399053a0cc41ce85d106f219d4265864f173e072445341378a8e350c824412d814214c414080eb8a4a23bc03d83cb1a0d039e70580a081470d0478940a1814203ac5c340a181d600345d780eb14c6028407580a901463e6407481e31f3214942b380590e9e341c21884330c2e149474d8544814700c405080eb01522e8c10d80a301d2078c18280e7020a021c3478b950b0a20ec5a287331981039e8c68b62814703ac5d180a1231a02a4292805911de053c051821b0062073c4e589ed145204148af40bb89f6157a051c0a9014214944778059029e03ac5d1821b006246345b18105010e1a5c34786830146347c69080bb032a0b5c8278757047e362476240bb99be04140fe873301ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc062869119c625346d8809701fa04440998ba906be06045b480a70995051616f80aa808b15e402240ab87a6003416d857914d1029e0a2843b20121dbc32a80ab1b7a088c21d80f7014e4022102c579059d07d6110823280870b6c2bc804305a20b944bf804587a60034534404387a6081457884ab07a600345288941128600b477d810d0d2e1a4c34a86910d060b4c3ca87011e5e032453c872f1ae60ec40b58009008a010c1a183250572071413b825103f607d2172c97f14d50b7e1e3802d041e3fca16dce0b1a2a08942bc8aef059b01045c682cd20010b465bf83d3001a2df2167caf107a6003457742059622003458940118856147c7b482050d06004436a400b8852002a166c67f0d950b2610686b0857f0afc82d42c18062440c34b86831c850afe11f8f0c857b048c21785d309761dac30142bb8be217cc64c42b383f633d213fc3c304fd0a4e1498caa8407080c6439082854f13cc30c42a1915634d44568d111cf90a660098ae6820f041c32b800308290a4e2b68cac815b0e747da80ac8513377c1c4428780262eda0dcc1b9009600344b341b9972a012c2b981b885033ebc8e1850084ff0f1c877418584920f4428f820112221bec34e818484fb1bc43528f3e82db3b24042404b84fa08dc5cd4049879e125c2148f9700921c2c28c800a809304f42148f97021e1c2c3898ce30dea002c35c8e6b0092026c23b851b02da012c2dc832b053109f611b85791729099e2e183a084c30aa41538874830b000467f4023804606120abc3cf02ad095e10085d682af00b40ab42378b0e08da126c01314c109061f1919c830f131c0918363046211b47ea8186846f15ec5df41af86320d8c263909b035d08ce088823282bb00dc8178e9702b908ce68583648463131c30791a88287164c76a40f782860b6c07b416181921212028cd3302c201420fec041118107de06c8178835f183c6d5803d06c6374423684c7086610c46ba867b1b7a063416386d3035d07c631083551b5107be02c82271b5613c424a8e4683cf404c0968e4083b313b42a241998332317c55941d5841611820dfc10b1b6106e60068bc0836f01041278f46822b106c0db40f7822a03da0dac2a30b62084a0d9c2270d11065e0cb899b1a41067e10b81f68323456c0c8419b8862397a0ccc2e7233d05962e0816482f317146c140a584fa02920adc3bb0a79054e15584da825b0de44c6410592ba3ec205cc2091861015e1598056815305e403b406b84ce2e7a02bc2af04ae1592011c0b902a5003602b819f001a04b401180a9020a1494302860b1c0e38e48c2806b03fa463c0cc41058046067c006860510f5008e0ad8057001a04b4011819f0c1a182c0828e071c7200d444a82bf1d2e0a4c14f918a82b704b4011819f001a183402b85250cc6041401a855f037e16ac0d74105804604b41d68104801b015c71c84f1007a381c72e8023033e00341a8815b1b46185c231845d06160afc1b882c900da093205ac025035d003602b80b51cc6381c7fb812d001a008c0cf815b0c2e1cdc22e8d290ec6214c6008bad05ae07c20adc0570046067c72e85250b12165c2ec8637036903be2c885970c3902d602b808d001a008c0cf815b1aae015c2928e5d1c0e066c30b845708ba02d40778853077d066e02b815b004638e47038bdf090105ce1f283be82b7056c096800d0046067c02b8525037646140fd8ec701de381c7fb85af007a05cc22e82bf05260a74789864e82e7187426585d90c9d056e77680568127024c61a41219a4206ca082c81d0a261fe2077cca7157e2e7c59e82450da21132073c13f14e902d605a8b9104022aba05ac1ff04162a8a054c023075a0a22050c4070825008e02b86d900b203bc05080a90e6e039c00e8213004a005c011805709d2149405a89ab05be08dc0ad84ef184245cc1b8814906d903be05080a900b202d485f80a100ae36ac07381d5014202a439b805700b202d400e821300464634274852502b608dc690916f01dd02d605080a90e6e0074109802300ae13a430880b481cf02840548737003a084c011805709d2388c7a7805909de02d62ff815a8153028402b852501ce02a408280b505360a94496836a816b015c05080e70152041427485250242308447790d5016a066c2778d7506d6341c16687670a2a1d3a090c0570142039c05481050a4a24b41b841058a4a089c7cc8e2311de43541f584ef06de076409040a980b202a4050918d00ae13a4292810518420fac30585bf09de08c40d181a702e5041605480e70142463402b84e90a4a07540dc81051c4e36bc694874b0eb21d5c1a58af516b617dc09f866c820b015c05081d5037202a407384e90a4a079c7fc8241231a341c6d787590e960d2c5ad8a8d0bee04141c941e780ae46340dc84e909de35d46838daf0e961da43ac834b0bee0bdc17c8755034e1d420eac0a11356015a054c0a1231a015c2748525044e3e647118f4f00b223bc13083eb015213bc2ff8e270c7a172c6ae82770ea22fdc0d281ee81cf039c02b812d014214947118c21033e17fc8a681cda1aa06d20cfc12d0a45039e07380a1025a308402b8e2322de0a946d580ef83720732073c057025a340c11980a11c46308429286a702aa4634298819f04fe0a6c1538281124e17340f3854517460e34077845b01cd067e02b812d1a06) (q (ReplayFast.packedGroup 6 0x146fc412d874e1b3c096902e83cb014c1d38dce83570e9c029839d07fe079401b838701b206aa0b9c0d907f214bc0b9427f8d4a1dea0fcc0c916fd009e2c38026801317e43bd400785ae04d4626869d1dba0024003912703f108ce21782b5097236643c38631080a0ffc0a5906d046509ce1a1827284a3097415680d5106108ce19986768427338c16d40bb8c6211f46cc86070bfa0ffc2d08d45017508468688dc08317074c0c541939f7a2e42013c0270466009c0c940458246119a021c2111eb5009e0138251004e15c44f24027808a009c021821284f724dc04c4213807615e4109827b1d5201e41e9800d171a248407e8aef07a6003487d8b7d16d20f1c25880b484f700ec03c83d3001a3aa4577802f21f60f1c7788c2516f909b68dc906b077d093685c869c808b009c0218044816b04d47398e92808b15e405a80450ae22bc2022c24d0dc20f1c01d826d1ace03242b88045162a3bc2136cbd30eee43ec7a28267805e2e32126c03b0eee18ba0a3c02f171102d60a380b51c162d220a3ce0b199102d637080411a2a382c0fd827b18ed01160178b8e804f010c0a38045004e0f4c009c013001a15e45da402787a6003401380b50af209b205ac059004e02d42bc83d3001a00b47d0824d04162ea417283d3001a0b0c06890fb095e1d1c5268c4e849b43ec24240b5805a0f4c006857916923e84621402787a60164006824d0af22bbc05a8267078e00b41e9800d04fe082c5d48bcd1e961bfc3818ce305a622bc476896d05c204cc0e2802684ff0f1c01682cf08c1099e1e9800d221601041e3802d1c6611840e7849918f902d61e9800d15de0f4c0068267016a1ca2133c3d3001a160c133820718ba1c9c6414267808238cc0e78b8c849b0f4c0068579178d084e1e9800d178d01160228146816b36ac01e842f09761dac23e83691b3218c42fe906707fe3c646de82c7016a3f0a108cced1ed10756115861702462fca0dbc8710aae21720afc65311ae10220a3c1470532057c0db828700260f4c0ea8da3176907560098807170906de009804107a62af455d8da3036e2a5c40b869e82bf099c1264147828e010c02c8a710af207545758af1085e00b41e28aef02be07ec87f803d1b5613c424a829104263f8472483bf1cc2379c108874882bf11840af82e884db2c4425882c283ab010c0a3857914e20164136857104fe2f4c0ea8291885e12ec3b581ee84ff0104016827f05223e8461184a90b06057c6284291808209fc1e3802d1f5206643b984610d26057c16986cb222d09fe48d8c8084db15c45e44213842624d401f8f0083ab00b47d08b7e828f051c126801303aa099c2b58b3a84cf004c7558bb683ab093400983d303aa2ce459b8da309162c6a0eac24d03aa004c1e98cb11966368c4038c6483ab07541264147808601642bc814683ab09fc0168f4b09320eba0dac1fb1d7d051e0da81d5028d07962e2826683ab0f4c0ea8a69005a09fc17882f308c207ec0f241d5845607ac81e90410c2e0b4429482df203e454409184d104560d84859826d066e0c5a0a3c27f028e07520f2c29107a90756565802d198a2d2416683af1e95051e115827f028e07541ea414784560f4c24786fd0dc60d7c306867b0cee0b1c0a341d5928e0a4417541b5857207940da8ba9005a09fc0ea82f38ae2126466642f18ae22d52148c70305a61bfc671802d21d506d60da827f05220bc417441b5844e13c40f781b503650bc67a8911719b60bbe34982d30fd10ba62b8858316b10b462a6854920920b7c2324291805a057c767860b02be15342a4904905be11ac07e837283cb29a4174860b03660bc402082ef03f60bcc14882d103c90a462b88a9f15a62a440178e6e83cb0da426386770cf6380c14881e485e72a5413d8ab285df0ba4305854d13d2152482482ef05be3432178c57114a50b7e16f8ee885df15c45698e9115210ba62b8911c857309fc15c82e917510ae6175827f128e0ae437e83d50dfe42d467181b718890ae64a382eb07a60bbc371836905e20ae43b942f1808200b4347869319c60b4c48288ed047e071413782270ae231e2177c02d04fe0ae423042eb8ae22b32172c2e5058700b487d8ef515dd09b6161885721ea09b216ed01f05ba0fdc1fa829505463a6c1a242e999922b2c5a4802d22b9057e247860b02be385447a8ee920750b9624c84b118910b865b48bcd1eba2bba16fc37922f10b6e10a86cc85a3126453342b984160ae2167c49917990b3624c8cc4857315c464f428d9b7a0a32025c0c916e1010e021804a846715e41e9800d1735012e0c983d3001a0f4c0254043808608ca13bc6910d56417c77c42518af20f4c00689e2846715c4119857913c508ce1e9800d13c9081628f850a832f45e40a240438ae2010a0a2c4ed0289060617085e7032d0516724832882232dac1648baa8157083c79a40978bb6461c69288c280870b6c102804314d60b7c5358041078e01640558bd31c0e13c411390010e021bfc381869119c60b4c4a68db1012e1d4c07e8133038a3a0c4928d3d0b6e06344b880f516d502ae1888b8e80870f4c0068043028a0b32053c0190709010e055804300b205141e9800d014e0f4c0068041078e400438086ff0e061a4467182d31b621cec3a98111047e07143008ba8814f01041e3844307a6128c8008f710e02) (ReplayFast.packedGroup 6 0x2752003c0650ae61b840038ae2812b34041ad40078ae6153c00380c10dc20d02027c5691431001e02781550a9e001c19f80c904b2091c06887c2800f013c490811b01fa3f2420a83d100f605540398f11085e0ad41b68517012a001c10683d880e70bec74883b6809f15cc7e486e11722055401c807b043a395c3ae8fa70756460480881a708c6068c0ce807300ee013c0588177053a048210ec3d3012a15a41ea4065843a0c5c03240e98192270a032c54f062203a406080650ae6271c89c8b2280cb0c442a78331138a2c5c06080c903a22c6c0328de920710c462a7857302aa0c4472b8fa7058e261407e8af916461c5c5944317843a153c18b80e9018215cc1a0c305172503a60f1854f01d2096412387f486572e0c6808b84862f20340aa854f062e014c1d3874120250c5e2b9830506a90876705821d15c20c5c19582f31386032467b8ae6865715a41954317901a0cca10ec317043a3cac01d82f31a2a3aa40fd83750ad22ea41a080c919ee2ed21a0c3d1068227ca1d4ce9513b50dd62b48b8c843b00ec5228415066e0f6410e8dc30d921afc27290ab05f50d0628f8006862f00cc68781fb1d522914406854f082a04b41e8851f062e001c1b14317849e15a413e813506d509f613e8fb685cb00f44c483a51f060ffc83f8d8e80bf017c5324265873e22f400a8f828133093c67e826480bf0bf4170805f01323f4c2a782710631026604c891d03dd026604c8a4081af12cc212409981ae02642a78271874a363c01e89891f0613ac1f184090562140c47540d7890a026613880d7049e3d0c1e880990d3e1bb41728a6081af09c425b824f1e860f4404c869f0dda035c1fd8f6114c1035e21781550a9e121c244862506820c5c1df807d01ae052c16887a50f4e105c3b8431787a2026434f82d30d461cb428b85590906032428680648577130c7e34271948209c401a81550a9e0aec8848fb106ea096418b839900fa03746d782490f120ae609e82b8862f0ea47c342bb862e09c60ed902705ba089c7e982711b3608fc15d849f0ade2afa24fc3d1009a3edc37886a5013a04f4238c56f15a9017e17082fd08e2017a24cc5731365125e54b8d011525017e02f8a40857304d453d405f935a017c15c84850927296c01780c921ce299a245c02f06170c2c72c40078202001a15cc9ad01920ae4245802f21ce33dc55c42b981920f4425b8493005e396477886870d0a04d436390a114ea3a2c15c4493860a2a5a240c3051369017e02f856914a1017e02f8155135a03241d28e6880bf12047a1848b09060324017805f21ce1a1437490468917341454b4481890212161d28f86890715a44de448194c212047a190a10d0a3a5436589bc890315a454e4475896e11a2238cbd905c111b66e380c91b2d119e25b8d8b0f0a11a2230cc27062a30aa22dc24f19fa472212dd171066d042612d84888027004c084438d80260e32074c01301d10b5600982d4889b004c8d942478026091a225c0131aed10fe0098ab0886f004c697441b8026330a20cc013121910560098ba28827004c562440180262b0a1f7c01315110fae0098a2a87d3004c63743e1802632921ecc013177d0f560098c9487a7004c4ca43cb80262b021e3c01319750f160098cbc8787004c65c43c18026257a1dbc01317790ec60098bc0875f004c5e143a1802625821cbc01312b50e560098cbe8727004c51643878026324a1b9c01318510db60098b6286d7004c6034367802630221b2c01318150d8e0098bfa86bb004c651435b80262eba1acc01319410d560098c8886a7004c4cc43518026329a1a2c013144d0d0e00989f8867f004c509433b802631aa19bc013170d0cd60098c708667004c574433180262c72195c01316850c460098b2485fb0c4417e8a651efa0cac5d8832f972e3404575432b9c1615a45e3431da0220eac7d7881e86230bf4188831d05e62962060c07b007626241d28f831f6a0fd40608f8708110c7652c8adf063a0c965ba831f9a022dc218ec03b1d460c6e2b48b7c858f3ec4809901509aa0b1c7ba431994820c5e5988a6086233c5c17e430b8d0a093c3844305809a36d437886a51d4d0bf617882e900f20b8217dc01313b90be64c591b6815b01ec019805307520a1405642f5a0ee262401d8f8303ef3a5c0fb42f380760f646e4425b84b6121a178c01317750bae0098b9485d3004c5bb42e59f6e393452742e18026298a0aec3ab02b90b7e68f8e0485bb15a453442bb8ade295214ac295172509565c882bb173d054e12a815321110b6e11181db053e0a741ae883685a30ab47434241843a415a0bfc73f09f6014c1d3839d00f61b3c8178179048243a46938fd102fd004e1e980130371009e1af847d01d6009c30488a8835706ac0f24287826a41f2083c135020d009e166835f08fa13048aa401387a60a1c006802700260b3e48c873f09f6253a129c1db1b760da42608dc111e20d641298ce121590b361b4863109823552009c3d300260a1a161d0131eea13ac1634295973244045af41d58456185c1af8123063e0754151858d05290756115861706be3d24091831f05ba07541fb82c2858f0e9c8ce86e5053e140c39f42c386be048c82585d310da175414a42878ae20a1a15ccaaf23922a5a14ccbff0022319a143c299050d0a467e582910df50a660f380268523))) (q (q (ReplayFast.packedGroup 6 0x2e7a123c08d05c108c60dc81bd82aa06f2007c08d001d06f60de86e1001d06f601181551c16007a0d8c50f0ff102a60aa82fd00fe003a011c569004615cc5cd4023840608c4370856910122ea401d8dad02aa01fc17e807b015200441e8854f1efa008c4f1829917aa0c445e6402389920da416f827503620aac0de8939004502a6101875d1cae1ec41189011075646bc0d180a907bd00465ee8247040623f412e8011048e080c131836d0226395412d42639b8e1a743638f1d0829097610182471c160baa123cbdd0461004600882fa846308c440482028463080c20a815500fe0bf403383d907a20b241b6420589ca00bc0e786c28407055400740118022097c4c581b8802305540078011011a1b8407b401193160554007815500fe0bf40dc8f2d00663eac20a828507a215a41f4801106d5025e03d809683e300f40f841e9a1f6278a0ebc035054105fe1d2826481c7038c0bf41c584be080a0d6c3bb19e1069e5ec800c831b0f5c006418b87ba0032073c3db001902761fb8d60809f0f246d2400f803e0274073800f0a9e013c138818d11aa062c1a0418d8a9e09c412c81a7031a0d020d3c3ab100603da0c6c54f04e2062e68081d713b5013e2a7804f08860b940c2834081ef15a45cd404f81ee013c71c83a5034e262c1418e071c7213c425f854f1b5610bc24a876b1c9215142ff810904c6240a027c4bf07ae0e944c5804f005a454c2b78b9e81ef262c25f80f709e238e47038283074a069c217888d1c2903de4c5803d01ee0a6c2ca80df0ba208ec118896481ef3ee42a78259097e00f41d2818b085e1c9c643823b03d203dc4738e8909d617f429783bf0f3a15543d140f7885e1dac3938dab007a0de41fa80f7004a06341df85a10bc21d948b4418b8a9e062c197829283170cbc645404f809e15b4123400f81ce0274007801e819b176c30c400f835a110c01e83d10a9e2f7413880cd0f5e081427882271c0e06cc8c2818b07e203642f68f7b1bd6145c1ee83e706be42341908a73091e0714168825d01aa0cf46db817d01fa16d422790450e163bbc66f8377001e28846b789ea84fb3fdc68888e6840b1ebc2b78204819b110c2a783ab2022460446a80cc84a304fc5b642058ad22f520d6cbdd03590756026804113b506c687a8250835b153c1388f17034f0c145d840f7835a38340d840e783720c1404e801f01ee039c0d341d3849e18aa0d3c4f107a20bec1278715041610547bb81d481ef0c1404e801f07b2039c28c83d105f61134016909481cf24641ad409d803e0b8404e805f0886153c07380f704e2298207bc54f05ca2982073c38b0631027602f844307a2153c16e84f111aa089c71c8e0717ba0e941f881b3230a3c247a185ed0a520f7424784c91bd60d7c145908d14e6074c11f82d104ba03dc19e80d508e205f421480fd08921c2c67186e9013a3edc07340cd99de13cc275801d02e502661e88098803f007c1e880cd040a2dba066ca59003f03340d3801f04fa061406681a7003e09f41608b8284fb09f402f8317093245c40f184990a9e4514553842909220cac2648b9f08e6189c55183a5131218fc452432b91360e948998aa2862f153c17c83ab20223ebc8c08bdf07be132418b427d95262a6c13e89b11b8e1a7c3768705152e0e940f1872284fb153c17c83ab202246045ef8a970a9e3ebc88f401f819a262c0d3801f04fa0b044c5832b005a454c5c1432b830a280a13ec98b097e09f419591711316078c25f827d065645148998aa3074a3dfc44d84a5173d0cae4c584bf136634044da831b874a0f5a13ec1e3152626c40e88497074a3dfc44d84a51541007e00f805f04fa201c2b98a1484fb315c50581d7805a454a0d3c31b019a007c0eb8f7d0656201c7be81a717ba0cac018854f09920da416f82751dc608fc0fd827d13b50cae5c28fb70dd61bc434886a5214607ec4ea83d1005a4374357427d9f6e09f437581330d2242020ebc1d70a9e0be44c583ab2302424406c8bdf0a9e18e419583310ade2ee2198c3d1009a0ff46d2855111c10cae2b78bd083af2e24403832b1efa2e240eb8a1e8657153c17c898b0756460401b909105022f7c195856f11ba32ba195c56f198d0c6e066805f0636296c7be8bdd14ce10a41958a6114da11cc4d6432b892210a4264836914c226b4479850719ed0c6e066801f204a2f742a783ab230200dc848828117be0c5e2b78abf11ba2b52188c42908e5033617481b900b20b8419b821d100e0e8417d80cd03ae0d6a123cd011445024e2b989d68087091c315401f803e010c22182fd01263c5c40389d2834f15bc4f34093900e0bea021cb6f0086393c19b4043860a2e1200fc01f0086069c22182fd0a9e024c1638573184e075e7db86eb0d8e390a049c54f06e634040f38092834f34b40dc404386562dbc80b81b8803f010c0d383110a9e0ba401b843500fa0eac8089181058e26147d783df09863fdc22f889f03be075c46990630162007c19c43119a5a045c21a8ce903ab15bc1d74043808601640d381d517b20ba20d3c31b1a5a0872021c1a708860bf402182e90a9e0eac8089181058e26147d78bdf04372dd446e8b7a808734b420a854f03ce0e3410d804306c5086e10d80311c363eda10ec56907b1069e5b78d2d066d0676110808682ef0bf4003805e8243032417d40658192) (ReplayFast.packedGroup 6 0x3a642694099826a09dc35a828680871ba4671825106b210ec79140238216129c89a811f225500461ec82fb0242173a007c2ef1e810016021800505fa06140084005813200140118e570886003c0568033200e04ac3ae869b0a9e01ec021901123020eac7d784ed0a7e0fe467d83e3043502b6221854f0132001403b80238086008a002c043000a003c4e940998086003c04c80118022010c0078b708133061452c4095821a297203bd181202216cc03d8e9702e501c61db90f305e1010e2b9804300220d02021cf7d0085017e5cc8eb31725010e008800f0a9e010c124805f03ce025202fc54f01a20484038401f8d2a1e5434786f5021a129c09e83ed0d31001600f805f05fa110c0028011001e153c03b9171015a2dba03bc077000a007c02f82fd08860044007809901ee305c71c83a5063e309a07bc9530a9e012c17a8cf7184d026600f805f05fa110c0028011001e153c6168099182e02b605683248133010404c4077800a017c00f8011001e2a0c1248fb31efa2a1a02fc46d00be01dc046805b0022078c064800f01a21efc5c1407788da017c002801f002208340178a931c720e941828aa280bf11b400880f6800b003c174801f000a091c02f40058086371c34e869f0d8e0b4c72c800500ee0acc68a40779b8e1a7436382491d5a1002021c01105d5007e02181d3003d010e00782e900220f44064804280e309643e1401f80fe007c016801100e238e41d29153068101c60168011001e454c1328c2c8023093c10e807100ee003c02c8011044e13c4703849503d646140d9913b2286149c22e816504fa245c15182af040500460078077043a004413a80d103d20c14511801b874a1f22008c071049e36ac01e8059043a01dc008801b001e106412d822709e2381c24a8ee91fc203440908de7219e1eea127c24f043a01c403b854f015a0972127c071043a01dc008801b001e0f441a2825b094e13c428f824f0522082c20a8f7701a204843e5425b843a01dc13a83ea843b00440e9801a80e3004400d807103a703241e881d283bb39fc7ca41ab8192129c2ef4191a21a3a445e6407780b601c40c8902703b6153c80883ab09e601dc45482628323006c0c88011001e0874221805903b60f442a78f750a3e093c14881fb03560774700873e832300441e88191049e3ecc1ac86d904b60f1a0c8c1db001e153c1618275049e3ecc1f08353032109d6008826587a2093c12dcdef041e0014000827a84a30d6486b83c281633394787407180e2006c008800f0a9e094412d80b1074a0f5c4c4902500b201fc0fb90cb002a0e7c1188f9109da40547008d13053e17444418131025208ac0cb90b722c902c6128807104b60e941eb854f131245e481280590022006c007900f1f0e05fc132827109ce13b480a8e011a2635d4158829f055637dc1c18017077e38bc29f90f104de0dbc08e80b1027a35a2058c0b113e109c61d2917907020e147748451002e0efa132c56f141d096e128801117b20b0412d425d860a276a12dc305140d094610e854f03ce0bea10ec30506b502c609a8d6880e3003c2a78059043a01c408283a51312034412880b103ee005400b839f07ae08c47c8814320a6163c70083bf056211e4862844084630dfc74b88d903bf334444e40b1a01e096c2e4825d0f9d01c610e800f0a9e01c4182823080e300dc8089181075646bc4c290531baa2f7c26c80711faa098c0ef875b0161098e1d587f911c60c72038c3ab230200dc0388077003a3c6c4338451077d07de1d28f8303ee0e1212ecd111fee0e0212dc569147909462b481e8846315a4511401b802201fc00f8023001e006c71c83a5060a2dd2101c36f0c9d006e008801b001e00b41e8824f1bde43ec3154177989243ec2108c3a8037008c00789d3002201fc00f803d001e153c0ed83ab00ee006c677801d01620b2c87a827480230044705817680bf010419b802f040500460bb80110462032400782510366017c221805b01a202a4306912284a30044118804107a2122c52d423182ee382c0bb800f07de007c71c83a5060a2a1a0bbc2dd0022010427a821d0dc234541148569175205dc22186e10a9e0bd45c69133176905de1e8817708b631da106c04104070f4418541bd8bea043c253802f1cb21a1c38686e711f6113a0bac20d10b1057608180b4825b21ac29a886e815304c420e87ba812741945d64023801e0ba2008c54f0022008c22180930dc202a424080ad85ca09c2054c00f0a9e110c81381db006a1b8480883ab09e601446778077003622a400e80b105b604c420e888a8127004437082e080471b8402f40118022008c5ec84f5135a382c221854f05ea024c1d489e2812715a4506402385f6008c79682e08047153c170812d00460f6474a835a804715a41f4401180be05dc17889df1e5a0572007c1550046003c2a781bd0462055400f82590126016c054801100763df40f18dad015a2e64214849116be2e4c09f8f9a815b09246ed40938046024c04682028127096c05681bd012502b62a781bd0462055400f825900460a142a780ad0eba395c01980a908860044808918107560a0429f854301b20f7c8488d650c7205ec0ba864704a2154a12dc01113c206f40118155003e08c400880a90886153c3ae8e57202246041d5853f0a8603641ef90911aca05ec31c86470ae6)) (q (ReplayFast.packedGroup 6 0x29a200fc01f00e20224370803b01a2022c68783dd01fa08a404b89df091e03240a38e910fa236cc29a868b0f9a1e5414b81710f8a196417b8092811301c40058a6480e301c4370803b01a2022c6878f7d07ba03f41148097011202a44ed90f313c102a63d681648113032474880a50fa101c600589ad0112002c03880c901a202a406d8223007a032402084a701fe29841d28f831efe036407840ff84460f3407b80f10c6212f41b090750cf20eec2e3848707f6004207bc52d104d03c63e085370a721f3415387d081b7002c03880890192034406d83a507ae3dfc3ba90e901e214ac27d847b0abd03c61d280f11f223a3443785ef14d903c67ac8dd50259036e53080ab019236cc34286e919c633ac798823f09ee3c3406bc57714d902ae0178a5a814b17d42f780928113002c4d680d1001601c404480a514ce43cc53040a5894e13d41d283d7099e05fc1b08493007a088c6c7838303ee16cc1f8839d07f200741f283bf0aba156c13785a71f3a17b453384291d5e1c2c2224089819202a2038c089007e01ec370803b0116343c114812b19f601c482988c28113001401f803b011603f45e78e9113c900fe0028a6a803f042c044800b05f60bc4170803b003e03f401f401f894e0324068801f0d520db200fc07b21d20324897801f082a17d419b822503e205d2044c00b099a0edc17d80411d223fec07e869f05a602241e589210d960cea044cffb0d3a0f3c24e84290ec23ac201fc089021e08a420a401fa25e06f420a400b80162f6400f803f02ce278a01fc03f014a002c00f80ab00b2035c5118eb31fa628da06bc02d1cb21a1c342869101ae42845ff813b221a2ea4105894a81af00b472c86850dd203248738cb1134e304c36e8f6100fa14ac1fd809d1bae465c0c840ab800a28ec65b80c9005a439c72c906f199902967be800a807f002c5ec803f026a007c052800b003e0e9407f80db00fe03440f481291071029605584a7014902ae5188cab079a38b2052cde1030a288a01fc00b17b2007c0058059015603c401f8031014a10ec1e680d1221e07a44f1802d0b16430c31580d70d0e1a143458ba90d221c743ca894b091e12f40b881ed199609f432c865d10c620f4184887e81af00b42c586870416386201fc03d074a3e0c88781e903ee0fc41ce803f1cea278c0168e5921861a2c66286f71efe035c66540f1803e443c4f1807f005a396486190e509bd02ae4f990c3181d029665590c3144500c60188eb3198a430c51b40319956288c0ab8cb0803f002c5ec800b014a047c09a80ff02ce007c01880ab074a276c1078e10815700f47c383d70706053422f88808063110c0b3813501fe02ac1eb83a513aa07544ed8031232102ae07f89d501ee3dbc787401f82ce03fc07883a507ae007c247803d07060fc44ef842b015503c64ef8de113b5007e0b380ff07ae123c4ef89d5003e087c078411f823e27420c2c0ff019200b469c828682e7430c4f84139888604e20b6c005173902665e48005094e02645b5416781fe00b487640a580162f640524139800a2f24163898501a72edc7598bce814b0294069800b023e04e402c803d00fa277c4808dab086a0efc28b852b1a8a083c04e8dd71f060fec4ed8eb31ec203dc3758167051104e601e810d041e3f2c3478695074634244f0843b02720e944ed871d097a059209cc3831efe0fc425689e6823f03242e740b1800a430c4f240a58016034c052811f0272277c05883a5201e05962bb89e6816327540ea80b0827300b48588ffa823f029402c800b023e032403289df13c203dc78784351f0e1a3c1d2871d13b5047e2e7811f027227844ef813b80fa047425b8d8b11e225da09cc3a501a201fc107823d222620d404281310d1e278485089da823f0f5c07bc9df096e278205bc04b13ad0296005801f021a129c1078fcb014a032403280f100620e940c481d513b60f3476b40a59f961a5468487950d1e1ba4671801f021a129c06d80b702e204ec09c80f7074a430c05289db13c212f486340f7803e043425390c301e327544f084e51efe24fc2f789e6803f04341e7801f1d223c3c4ea40a5821a27540ea89db11fe279c1bb8ceb095a0d34707824b07e60292069c20f000a05844f240b79a760212056c005179d01c674b8e9e808707e44f2400b80160f62008c38f0dde1bdc211400b8086004400582eb12320db41ad843f1c21002e021801100b2002c038409f86a60d7428e89770aee0a2425c835080e301f400282f107420ec46d5843500460d6c75983b7117600d62bb83ae80470e9c029839d1c820f8c6a3400b8086004402c82eb000a0e841d8843f1f961474347869500161e5468483b70876008c056835a8047076c08684a7006a0e9c029873f1eea0e7401184fb018a02dc1ff841502d6034c111813305160b1414684f301e2424a021c01105aa010c6dc835b1cce0db2021c2d5002201c46dc810b01ee083c041868f0d26338c021811d06b60ddc0268eb70266188c04f868103120cda07bcdb905aa105421b8221033a0d6c1e6804d066e062476b40718022001408f810b041e0d6c07b8070823f0b5477c86970d0601f401b83a700a6269439f839d0762458c27d818f07320cdc82d823f0aee21dc1d74071888601c2085c005076103de21d80ad821a110c7e5816d0d1e04cc374871d1ec2) (ReplayFast.packedGroup 6 0xaec045834f096601cc25b88651ada017a039c08f057601c4092800b04be01cc6b6916d20a2188c17f80191ead01ce0058005003e01c47e4808f024a395c02182bb01160d3c0688072811732140118a3e80e7097c12c824510b5012621784b70212012471f873c80e3007c00580051ee629ac4ce8bd280bf0aec08e8435229201f425b8cfb08ea362c3b581090c2a0c0c1f1873d1d4a03e41d284d7014d017609a813d1829008e020802280673eb456740318e1a17d4772893c80470724673805c803f002c12f808f003e008c018807301a200cc2bd81e913c62f1c5da84a7079a05745b48e251bfe2e3435084dd0f2a39e2019c03b00f60e9483b8f831efe16cc1fc83e507c6459c1cd80931a22156c433848d091e04cc019858517a900ce01980c901161acc671824510d100c601d807b085e203425b876b00bd008e00f808f17b2008c0188bcd13c62f1c74890f301fa043c5da8ba91f7a024a018c57b0015008e047801f00162f640688d7f029a15ec5e689e3027a01c200fc08f0016007c0118a6900622f1c88780b713c61eb40d5834f17a902de4b5901123023a5c06c81792212384c5da4031811e3f4c00f4023811e007c005825f004602dc3d68f7d1f1a00c42bf90c313cd02de8089181075616cc7bf83f907c6442401891990afe2ee2018c57f14d9008e047801f001626143d68f87074a008c10c81612332276a011c1d504be29844d68a6d23420f340e8834f04d1007e047801f14d22f340118031178e42148c04023803e2f34047800b00463acc5da4023874a008c06881e90f9101d60ea8a611766276c08680c91ce9007e047800b1efa007c8cc8d90803f2ecc1e7801e80470eac807918107ea40442d9803704be36e48bc910900a60ef46df84091a4e01d40118d6d034a068c16c90df038a26043cf408f846e002a045c16b02de03f47de898080e7097c1d587ad235e3f0440740319efa00c4534405f9afe02244bb8d63118616b403d8f110a5643a425b842f00e634fc02f861a811312141304049896e10bc2058fc4806715fc4f3401f976a2674530400b800a002c5ce801f001600cc02480dd1e2214ac874842f12a635fc15a82eb013a12dc4618e8900e636742d68d3f00bf38ec19385d120cd012600580330092007c02f808f029a034405b8089173204f404584c306960dc4421408f824a3722045c49d027a212a02fc00b009200cc044801f00be046c06e8953011e08e46d58957086a0efc295809d0336351202fc0ff00bd022604583868093007c019800b0092395c3ae8125011212dc3d68b9f061a0d2c11c84b30b92075c46840898016007c01980491cae04945c8869b1f4e0a52039c1251f923a34235404980160baa019c0890017007c019800b1fa6042a005c00b0066007c002804901a235fc0a680051b9203f40328e9100e204d460a4065800a2792024c6e11e563e9c406841b072a0cd420a80b906cd002e019800b007d00461fe85c9002100ce00f804900ca01640398f2b082a3e9c370803307b20cdc1b680b9076d00ce79580331a1e427420a8fa71cae01ec21790e901ee0ad422c82e322fa230c6ce83d906da0ebc16b85f10b92233a039c0650092007c01d8a45082a036c6bf844b00e5036e00f803b148a105409080d100b201ec21790e91afe0f6415a82e312f225dc46183ad046645f46ce846501b604d416b88631082217c208847f10c1036e1b285f101b501965ec801f00ca0122038c0c90f79019606883dd1fa6366c79586e1007637247be8d1522fa3aa422f81fb029a230c2718143080e018c03881e9019201944ec89e101722742038c84d108e10444244063826a04f44f88be900c62ff2024c071009103de6cc91370f0e03dc8ba411f87fa004207bc0bf02961e4c0a9902c8093002c534800b05c2002c09680d1003e012407b83a51f0e053415c884481ef002c068801f14c2047c0938d91096e362c23483f7125e03dc30d412d819226b208fcd91071612dc89b90a10d0a26b4064858b005629b48be84b30b9221f2024c049023e2984242807d086a0efc29684f5074a0f5c8bc8e371f063e4400a803d02860e746f1815e823f01f421a8d91009a0efc29684b711e213d44bb88bb2142358c342861b1b3a3f946d58389047a00ac08a8a79048226c2024c04914c203fe8a4807d086a0efc29583a522f202748058f830702180c01e8142809336448a4813a803f012400f8b968093007c02482ea81c7038c6dc408b867e43046e4404997b2007c04580491735036e2e4887e8093034405b80db009103c650b90f31421012607f80f10c86275c5cc895512a23a4402480fd032503fe049805e81e32e7c13e85c90f9d036e3d680a98aee2e7a049c03b20ee46247c1408b803e02260058a5c803f007c0448bd905e1022600f808917b20f62044c01f17b2022c0448d15227e427420a835b0a3a3fc41db4089a27e345484e86e1000a1c441ad83b1082a07ec7308517006a0f3402684a7066e17d427280888117007c038cbd900e10226373853b0dd61c841c886c509ee0afa038c00b05c1007e005801f00e20f1c5658a310dc201040648f7d18ee051c68a8cab1b6607ec1e681cf1db101c600f807103d203443708d150452278c5d48dc901fa099c6d9868b012e1e543e8872f05da0bdc3e387c5051e0602038c01f0016)))) (q (q (ReplayFast.packedGroup 6 0x39b2000c01f00161494006800100f60efc01d805f1b9201240958023046a25d44618f83011e3c5202fc03b034e1494006807b077e23bc217802311863e0c4728eba80470f9401140498a4a01ec1df845503150006005801f00be04a48a58001009203440398fe700c601d40c540638a4a008c1f180c322cd0126006852500920eac3be91668003007c0a6805f229604a40058525034e0344031877910660efc064812d084e277c00089e080eb1d2429283bf08f21f7a039c7ad001901c68e783be80c704d409e82b902e6303202fc00b001a3f4c005801f00be01d4068800d0a4a0534031812700e20dc40c58f7d1a9a00ae1df8453086600ac2a240718a4a3f9c03b85ff00e2005c043808f1a060e24039845d05b1023e70b80bd1e25021e00683a51f0611740c640718a4a0efc22980710862115c050407780b21494477854509ce13b46ba846b06f2039a031c01f029a002c00685250c2e06ec7eb854503f63df42718e17017a018c3a58f9e80eb366c0064073a29a09ac76240718a4a0efc22981ad08ae427c0c6405f80161494006801f075646040c68f8708be11440a6805e805700ac70b405f877e00c63be8b670f1d00ae31e81ad055634ca00fc00b005600ec8d1801f000a017c70589e5008205b47b98bab03a20d1c0ff8268805701c4015843b000a007c02f8043007e00c400285bd016200145198cad005a0f342c58e130c561a1c342868b193608fc348871d0f2a021c247817103f609ca018c01f005601c4018800b00fa33ec002898907fe25bc4c483a522f2149c0fb81971c9200547c885a903be0e7a038c02b0876001400f805f001601f4068803119f612dc7458f87074a01c42cf826080e312dc3b58ee900ea3a2476d81990a823f9408a402b803e017c039803f000a010c03880050b7a00ac0268e75015901c602f801f00e601c400589891b7e0e948bc898903ee00541cf8077077610f474e90c51f220ac474b850280ef0e944c481f7002a0e7c329917900fa0efc294852722820ac414f82ab0c8210240a8859301ea03ec2e8813106020c2433a84cf07ad01ce045801f00be00fc002800b008601cc002802b00ee244c6e589a881170aa415281510e6101de015804d086a001403e83bf1dd2407c86c8e75179d01d64c78e0680e7002c00f805f00e20e9471c8f250a5245e4002804301a226246df8ee90706407c1c08015179e066474d853f073e04f4201883f23064502038c00508260e4c038839480bf007c5ec810a8063007c085402b800a2eda00fc07d0016149400688ef077e10f421a801f034e00ec01183891f0609840a240239ef607641fc401f803e002c292807d077e109c011810f034e00c4015805f0a4a23bc73190c3121e288419486dd1a061a3c339405f8a4a003403e83bf086a10f473183a500be25a40cb402b8016398c292807d077e109c21e84350046007c08781a70062129c47789bb12560ca42a285ed00be2ae436e86850e16162c227802b1ba5017e00685250a8a3dec7c8403180163a4400089ac8047007c173800b0a4a01f41df843511de398c0d3802313462b245178329005a340c0fd81dc804710740114001827a129c34c83a300623be43598001081e1c7a018c3cf19c61bd404d8477047e189476240239d22277a00fc00b0a4a00344778e63003e008c01d91a3174e43cc5d08959065241da011c01f0046002c292800d00fa0efc21a843d11de398c1ed818b099e3df40188ba70c1a33740a2837d11c900c68798074803f002c292807d077e10d402f80230062002c292800d00fa0efc21a84271cc63df400f8073145e32a40e8806080e73ad450f8071819200b48734049a022460427683f88063002c01880491c162e4202fcba5009308d489640318046002c292807d077e10d4731803100922e9c20e8e9113b10126005852500fa0efc21e88ef1cc6012402c83290c262e62024c00b0a4a003403e83bf087a23bc73180590652184c04a8e911efa03c2018c0230016149403e83bf086a398c0188ba7083a3a4450e40318016149403e83bf086a10f447780590652184c5cb402380160164292800d11de0ca4808401f95923ad455b400b8092017c0118071003e002c0028bc917a62794253810f042e3efc01886b48093008c0478071003e01da011c01f004601cc0458005234e002c00f804900e6008c0458347000a010c0538b6b1ee604d46c38e92814f001451d89f5026a04040b490b90d6901ce024808f00e201ec011801f0016097c0028435023601cc25b847508ce010c06880a702b227947b98d97115d029e6c584b71ad6199c2438f87074a1cf2039c049003e002c002805f068e2f3c03989e480bf001400f80231755012604789850016007c047802300e23e9c002814d00ba017c024408b800a2eaa039c0c9093a04f47fd8e7102dd017e24e8bce8093097c3f784c3130207ca011c049011e007c00580050046017c5e48f7317a62dac25381350856040c25a816b00861d7434d822f176e03845c7405f803e002c0028bc91ee62f4c5358b6b0432041a011c01f00160014038811909ba395c0218b8f00462792024c08f00e2049400f805f085e12dc23a8d8b0c1e04241f180c10091017e02f8071024a395c0688005003e010c0a6805d0f79017e0478071024a395c0688005003e010c7e4800b04be) (q (ReplayFast.packedGroup 6 0xbac00087af0151003e001801f0066003c041802f13c1003e000802f142e0e1c00783a518b2424413e8052806700cc02583cf0006007c4ce805d074a014e7d68b9e8097000401983a5212100ce1e78003003e2674175402fa04a06e200fc01f000615ec553401f803e000c1e78429005e00cc7a18dcd14b900ce01782e1000600041d591810f5e3f345ef80330afe0eac00087af1c3a2afa019cb9f1e7a4062017c01f05c2000c00083a5212240944d681fd08862e7c55685c9005e078c07288a31fca2282017c27d1b1e0ecc47484f30199007e53382e1000600041e7802f009600cc00f8aa5156e1c1413f86f0803f0b8400084c5003e000448e804900a6126c030404991120122029cabf062a29fa00fc2e100021314001801f14ba02ac031401f80ae000401e81af0476037c0248a5d003e0c5452b403380020e940299091006601767fb8d111f21014e7278000809700044dc88f911ee131402489af00960c544da404b898a26cc47b88f9074a403c4e0849b0b92012c4d881e309ca072c4598d111161012e1d2900f007a363c13e84eb1f061edc04e402f875646043d78fcd1a822b3c49485c900ba2adc5ef88de80070004001807500962f643d78f7d005e15dc5e8402f805e01042bb8bb8805f075401789da80970edc01a8643000612442148075009607d420a83cf00020d7c016825f02aa0f041cb844d001e173c83c8715066e032c063868f04960c8c11187a11d71012e001804b00a60d6a025c04b05f501d617080010f5e035a030ca610042295a027cd1f06ad000e000804f00062f6478b8f7d13be2ec45e2804180821c1437586f10d221a3435287730ea606d471e400385e2013c0018035000201641b484c7213601841b683b71eba426434e40618002131c024400380060bec02583b700c20ebc24d807386b600841b64061806e45f40008435022e0edc1d7835b028217241fe840d1049000e17d80010096061c1ad83b7082a334c03086eb06da0e3434886ab1ade000c0ce4061898e0da484d8059022e060c88d80b31b4e033c108404f80020b8478b8a64809301f47838f250a560272021c49b1a3900be28e804e803f2ae455781c714e90006030802f0086007c705809b00821494024800100e601d436586850dba38946134075805e010c00080af16dd010e03a8043013600bc29280010dba1a1452c8d8d16e101d6021809b005e1494024800100ea3fd472d407580b2397429288ef1502307401686dd0d1e1ce43b9832903f6340a021c0810136010403a86cb0d0e1a44223804280eb000400f802f074a38e45b740738a4a01ec1df803b00463e0a017c00116fa01cc000807500ee007c024802f010e02242bd8c170312082476140899a2a08a45bc83dd0a3a22dc052820516dd021e2bd800100ee1b845b8402f986e15ec61386e11a2a3064114802f039e139461785f50d8501ce000807300ea27fc4fb800100e601244fd804d0a3a013c4fe801f0f5a021a041c02d10e60744121408180022dd2029c51d00a501de03a80730002274c5be8001008600b483c8b750d1e1a4c37482d31af23cc203acf7d003d017601b81f72211014e026804e8097014c1d389191bca0e740f2814303410126000800516fe017400f8049009600046bf82f307ba123c5bd800116b608542168f9b16e9012602580750092372203ac04b0002007c5ec8d7f13fa27fc0448b5a80c707440484061800200145bf404b800a00045bf804b00bb3f4c00f404b808601cc02e80770002007c02585251e4a366c7be80631fce053401681d100ea018461c404b803e010c039805d00ee0104000808116b6012c23081d10ea61a1c342869119c621cc7ae8c4880970e9406887c901320804025408180e601dc045809480bb02040068fd300b90206053809b008600b402e801f1f0e0e94050808317c20202053c09b008600b402e842f00b201f400f84b71f0e1dac1d289771b1603f404080a180021a3c8508b748137000403989d280bb000402c804300e601dc04a814d05d2026c7cc805d0a4a23bc1d2812707ae00c40bf8271077e13ec0f0405d800201745ad409b80022df4107809980021dcc347821316f50256021802d00e6000400f8f2501a2149404a8177041e00043b9868f16f641c45ba40959e4a1494295807d074a03fc8079179013a3e447c18d11007a08f47f4841e811300041a1831513ee0e9480780878aee280203bc00113a501d61e782151e9a14543f8407397b2007a031c00108c22d6a02ec00116f60c545ba40438002296200fc00105d1002e2928d0306261512000c01f000a000403180fd00e6010c0058bc916d63dcc4f284a70169002e00f800100ee01cc085807b001600ec060805d04c201d202ec01f00020174039c07700c6007c00580730e9a04aa03bc0630002007c00580050252049c30b808701a2010c0858077085e3e1c74482b506f61d1c1df80891dd101de00f8001010e01760858005008603440a6805d00ee0e944224087803e018c0948073800204e40394077800a034a031cdc900c501d621784b7056a056c1df40638002007c0028d5b00c601d40218099007d01d600f8001000a356c031800b0c5200fc5e48b6b1bc22eda031c06300e6000400f800507563e1c01f8d590002007c002814d00ba2202039c0010215018e00080050086) (ReplayFast.packedGroup 6 0x8c47c840018002008c0098019005a000c0028b9d1ee62edc0048d808003008c00c805b0016007c0018001000a0e9471c909103c601745ce8bd703a244c2011c00b00023df45ee8019004e004e011805b003e000c00280131c1602340f18259173a09146ed4023800a000c4f2802308860014000800300160be41d59181131642445ef8ff701b218e401288091b920f7c6f5817b0c8e2f5a012cabd004a2b4a011c00b000600040028023131626fc03c8a3280470014000800300162f242628079137e0eac8c090911fee008a012c3fd20322b6a00fc003000a2f4c012803b0006000400291931b5a01e400f4025800a000c5e9801900260094002800301062e72012c00b00022f74009800b000600040028019004a009e0028003176e01045e74025874a424402e8fad17ad006600c80010006002c17c898b23022f7c1d58005179e000c0028e1d176d008e569804315b5007e5e48f730221006600180648027000c01f400b8216000e00080030a4a0034005807b17ba1ebc0108032801f008c2a2400b8006002c006800107ba003429284c91ac9002e001818b0006039c001800d0002003c00c8017099212fc2628525074a023c1c485af003e002c009401f8aea007a009c00100061494006800f098a12fc2648019002e0e941d580250052023c1c480131d2e418200cc01901cd008e292802e8033003426484bf0a4a0efc0d684c5074a023c00c800b01de418428282ab1e250066292800d098a12fc26483bf074a023c681802700460062013c7b9061e007a00cc025001a132425f83a50a4a023c6818027075613141c4801300323b140e090610b36357c0794025801a132425f83a50a4a023c68183ab098a3974027822b1e26007e0779060801f000c0c5800301ce003c01a8003001a000426484bf098a14942a28f15074a0eac1bc8e17017a364c31e8599080e00940bd801e804b1dfc03e81951a921d9a007c0350006003400084c9097e1314292854509e23c545ec8f7d07b6013c1158e1706f218f42cc840700fa009400b801d001e22e43bf4035800614940068001097e1324019c5451efa00be70b80bd1b11008600688fd1e2e1ebc5ee807b0a4a176c6a98d43026e01c46818dad02260a141168019005203cc00981a9004100a678181cc804f0c1c3268ec48043058c76240139e26028c009401f8c8a01aa009c2ad053a007a007c12f00fa0efc076802880070004001800f00261ebc03c8809004212fc5e3861f17522f542f988288043000400180130f5e009c03c8f7d1012187c0078ba9007636b46e48021005e2e6c0008bd50be612941a490a6805f01e43d788090c3e372403d86e117b22f541ee804f02f6362432340279fee34444614021998a332c607806f1955004e1ec800f8002003c5ee80210006004c000800f00f2024c6e491af004e230c00087af07e203f42bb89e717a21c3c5dc40279a2a07ec6e480791012025c8d7803b1b5a1ebc03d84e30286163c6888441077e3ffc28b804f07ba3624247817b0c8e2eb42fa853b0e4a34243c58b6c804300040078bdd0006004c000800f101201e40498dc9012e46bc01d8dad0f5e009c461916b1d2e3fdc1ee8001091e05ec01086470c7a0aac68f8dfa804f000c000800f00f2004c8d780931b92202404b803b1b5a1ebc03d8d111ffe013c1ee8d89091e05ec3238021998e30440108cae803f03540be4013801e000c00087af00f61b8401c8d19224a3f046d6877703f6187c136827d0026007c01391190afe2db2013c57f1759007e30f8b9122322d7a009c0fd003e2e945b28bcb05ae004c36d819e803f187c5c88255029e233c16b8bf080270914827400f800600040dc880900ce01ec00790e905c63724370841500f2025c23e80130f220db2007c003001e000403388091b92105407e83b706da04fc1268f5c802717c42fa83c4801f0bec00180010f620a1407182f1076e12440394003800600045ee83d9001e004c170808305d5004e1708035001e007c0018001004e11f41b480eb0b4a36ec0168415002618840ce852d08721a3c43b874319c6421a013c003004e000200fc003000200d445d835b085e12ec3b580590175003e0dc800f05f60004001803500b20b3401382530479003e00782e105f60004001842f09761dac024814900b211bc01b801f082a3484110838d010a1a5c34786710e3a027c13c8362803f10bc25d876b00b2052401b872b06be011409183b512ee0fd405980cf00d233840368025057a434427e81c2801f06e416782fa8007000c5e6801f0006003c017803300961c14378868d1b1a2e6a025c02d00c6323a019c041176900be0018a68801f3df4007401f80060004007801f146e0eac3d78fcf199d007e001800f003e0004019802f176a012c50c8cd30dd61bc434886c70d4a095a025c3fd075646045ef881a805f00bc4f14033937a40441d59181005e1ebc6888bdf1576406c56c401f879e00045ec8f170f5e0f744de8a311efa28f4247842914461724669802111e6013408f86eb13e604cc062870d07722ea41af90ae801f0f64001c01f000600cc5cc8083003e000c0078033173206e402591991441012e00f8003001e00cc5cc821900021ebc028827d009500ce00f83cf133a00ca028cd2d235d012e01e9011075601444008821103e068c0d840338006))) (q (q (ReplayFast.packedGroup 5 0x17401080190092372c78b8044801300340204001801a010400a80090032404426184c5091e008401380470092011402583c90002004200ac01900124044013800d0042015c00b804f0092005402040178032404402b802111862f7c01080d10092010402283fd093a000443c40159b960112004c0170032003401084c30012460426280150092010401383fd0e0a1bbc37b804b0aee07a48bb400980120dfc00d80431c6d006e1968260802f0f7400c4015801a0064004802103161494261802a801b00641d2800901ce00540068019074a363c275803d1f0600248079179013a007c2bb82b6802b0064006803d1f060e94010801d073a37dc05f8015098a117c018401587ae0062006c019074a0084004800d002a0e7c00d84fb002e46aa00ac01500aa0e146fb8dd509f60e6a00dd179073a0e7c6df84fb0139003600c810500420e941c08383028600541ce81a100ae01147c28026801300640108009236e015c068800d004e032400d400d80ae0112004c057008a0094013803900ae0024027802d00660064004804f0ad215cc026800d005d00960208021003246045ef83ab202200e47d788dd0091008e2c2804a80433f4c00c400d801a009c0168039004200fc01481ef004500868998033004207bc012400d800e00e401383a500b20c6c80780d104e205fc68989890c7e15bc00681b6800f000c01c8035000e013a01ac0510006002a011c023039e081c6b986870d221af40df90ab122a00d2028c039004e00b40298051008200cc0224051890a0062019d0391bd2162a001c0390ad2009c01c80030852006437980508007004c02f804f0072009c03080030092014c81c86eb0d223bec0224003800600ca030cf7d0031017e002805e8007110c02080030031017e01c85690025015e78b801880a72f7400c400d81922e02002c0050092017c030400580ae00e40028057001a382c0d380af001e00ec0e581e3004e055406880c91d82014c427400580ae00340228f7d0009018602b8038801b00341d840579c16015a02ec07b009d015e2b9800e8013110c03f800880a70e9402040519efa0102003c07f05fa001c0054001800203a2027c001148101360008b3880970004579404980022bb2022c00115bd010e000893280830004573403f800224ea01dc00115c100e60008af0806b0004596403380022cda017c001164500a60008b0a804f00044e1402580022c1a011c001163500860008934803f00044a4401980020cca009c00115dd003e0008ae2801700045754009800e0bf2002c07b0042149402f87af001d000e4c483ff074a01640fb8015080a3d5400b91790d6e) (ReplayFast.packedGroup 2 0x3c72e803b040e01847158040802b009c00c8005009e00b40e88f8904021a4c3c682d3008235cc1d280452122008a008c00d004e0124009842900c201041bb83c91d0a1c12006cbd90031000e0248019000646dc8c08bdf006e0eac000803900820ff414084f880030064000800997b2009a000c0090002)) (q (ReplayFast.packedGroup 1 0x43d6804a8003190c001805b000e014c00080d1019217242bb8013000a398c7f3804f025218ec41e40038002002c0018011001a0014013804f002a) (ReplayFast.packedGroup 0 0x18053008a006400480190006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24157 : (runProg 6 (evenMask 217) (s24157,get4 s24157 0) p24157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h56 h71 h72 h74 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1098 21),Z6792,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2209,Z7369,Z2209,Z2209⟩,Z3193⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5063 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6932,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2418,Z7564,Z2418,Z2418⟩,Z3321⟩,⟨⟨Z674,(R (R Z5964 u10 10) u74 74),Z674,Z674⟩,⟨Z1529,(R Z7062 u71 71),Z1529,Z1529⟩,(R Z2641 u116 116),Z3690⟩,⟨⟨Z826,Z6344,Z826,Z826⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z7201 u10 10) u74 74),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u56 Z2875 56),Z4158⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,Z6851,Z1115,Z1115⟩,⟨(R u44 Z2242 44),Z7408,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3209⟩,⟨⟨(R u1 Z417 1),(R Z5379 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1381 91),Z6958,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2444,Z7770,Z2444,Z2444⟩,Z3386⟩,⟨⟨Z712,Z6046,Z712,Z712⟩,⟨(R u27 Z1554 27),(R Z7094 u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 (R u21 Z2719 21) 37),Z3810⟩,⟨⟨Z921,Z6626,Z921,Z921⟩,⟨(R Z1815 u97 97),(R (R Z7239 u10 10) u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2945 121),Z4327⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4925,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1149 21),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2325,Z7474,Z2325,Z2325⟩,Z3263⟩,⟨⟨(R u91 Z558 91),Z5478,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),Z7010,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2471,Z7811,Z2471,Z2471⟩,Z3495⟩,⟨⟨Z751,(R Z6157 u71 71),Z751,Z751⟩,⟨(R u91 Z1598 91),(R Z7147 u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2788,Z3881⟩,⟨⟨(R u91 Z980 91),Z6730,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),(R (R Z7270 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4994,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u56 Z1205 56),(R (R Z6908 u10 10) u74 74),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2371,Z7531,Z2371,Z2371⟩,(R u56 Z3284 56)⟩,⟨⟨Z637,(R Z5767 u36 36),Z637,Z637⟩,⟨(R Z1495 u85 85),(R (R (R Z7039 u10 10) u71 71) u74 74),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2537 u97 97),Z3613⟩,⟨⟨Z787,(R (R Z6204 u10 10) u74 74),Z787,Z787⟩,⟨Z1647,(R (R Z7177 u10 10) u74 74),Z1647,Z1647⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R Z1037 u116 116),(R (R Z6759 u10 10) u74 74),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u57 Z2076 57),Z7304,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3142 121),(R (R Z4760 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4836 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1102 21),Z6798,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2219 u108 108),Z7375,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3197⟩,⟨⟨(R Z294 u72 72),Z5141,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1325,Z6938,Z1325,Z1325⟩,⟨(R Z2430 u103 103),Z7652,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3353⟩,⟨⟨Z681,Z5998,Z681,Z681⟩,⟨Z1536,(R Z7071 u71 71),Z1536,Z1536⟩,(R u56 (R u52 Z2648 52) 56),Z3729⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6378,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z7209 u10 10) u74 74),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u56 Z2879 56),Z4198⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4887 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1135,Z6858,Z1135,Z1135⟩,⟨(R u37 Z2278 37),Z7426,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3233⟩,⟨⟨(R u65 Z447 65),Z5383,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1385 91),Z6979,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2449,Z7782,Z2449,Z2449⟩,Z3441⟩,⟨⟨(R Z719 u74 74),Z6078,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1570 27),(R Z7113 u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2734 101),Z3817⟩,⟨⟨Z930,Z6684,Z930,Z930⟩,⟨Z1851,(R (R Z7245 u10 10) u74 74),Z1851,Z1851⟩,(R u121 Z2975 121),Z4486⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4929,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R Z6890 u71 71),Z1158,Z1158⟩,⟨Z2352,Z7480,Z2352,Z2352⟩,Z3268⟩,⟨⟨(R u44 Z583 44),Z5636,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1425 91),Z7022,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2481,Z7840,Z2481,Z2481⟩,Z3521⟩,⟨⟨Z760,(R Z6166 u71 71),Z760,Z760⟩,⟨Z1621,(R Z7160 u71 71),Z1621,Z1621⟩,(R (R Z2803 u102 102) u120 120),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z1001,(R Z6739 u71 71),Z1001,Z1001⟩,⟨(R u37 Z1969 37),(R (R Z7281 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u52 (R u44 Z3069 44) 52),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z176,(R Z5014 u36 36),Z176,Z176⟩,⟨(R Z1222 u8 8),(R (R Z6914 u10 10) u74 74),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2379 u102 102),Z7538,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3300⟩,⟨⟨(R Z643 u5 5),(R Z5786 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,(R (R (R Z7045 u10 10) u71 71) u74 74),Z1501,Z1501⟩,Z2574,Z3642⟩,⟨⟨(R Z798 u8 8),(R (R Z6214 u10 10) u74 74),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1652,(R (R Z7185 u10 10) u74 74),Z1652,Z1652⟩,(R u56 (R u52 Z2860 52) 56),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R Z1041 u116 116),Z6767,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2102 121),Z7315,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3150 121),(R (R Z4769 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4851 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,Z6820,Z1106,Z1106⟩,⟨(R u44 Z2226 44),Z7387,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3201⟩,⟨⟨(R Z298 u102 102),Z5180,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1355,Z6944,Z1355,Z1355⟩,⟨(R u44 Z2436 44),Z7661,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3373⟩,⟨⟨Z691,Z6018,Z691,Z691⟩,⟨Z1542,(R Z7079 u71 71),Z1542,Z1542⟩,(R u56 (R u52 Z2658 52) 56),Z3746⟩,⟨⟨Z883,Z6398,Z883,Z883⟩,⟨(R Z1788 u36 36),(R (R Z7227 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2932 121),Z4226⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4903 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,Z6871,Z1139,Z1139⟩,⟨(R u101 Z2307 101),Z7438,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3245⟩,⟨⟨(R u91 Z541 91),Z5397,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),Z6986,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2453 44),Z7788,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3449⟩,⟨⟨(R Z723 u74 74),(R (R (R Z6102 u10 10) u71 71) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1584 91),(R Z7126 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2753,Z3854⟩,⟨⟨Z934,Z6717,Z934,Z934⟩,⟨(R u37 Z1880 37),(R (R Z7259 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2979 121),Z4546⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4956 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1173,(R Z6898 u71 71),Z1173,Z1173⟩,⟨Z2356,Z7488,Z2356,Z2356⟩,(R u56 Z3273 56)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5735,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),Z7028,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2486 u108 108),Z3545⟩,⟨⟨(R Z775 u71 71),(R (R Z6185 u10 10) u74 74),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1628,(R Z7165 u71 71),Z1628,Z1628⟩,(R u56 Z2808 56),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u52 Z1008 52),(R (R Z6748 u10 10) u74 74),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1974 37),(R (R Z7286 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5020 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6920,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2389,Z7544,Z2389,Z2389⟩,Z3309⟩,⟨⟨Z657,Z5820,Z657,Z657⟩,⟨Z1507,(R (R (R Z7051 u10 10) u71 71) u74 74),Z1507,Z1507⟩,(R u98 Z2586 98),Z3651⟩,⟨⟨(R Z803 u8 8),(R (R Z6228 u10 10) u74 74),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1656,(R (R Z7190 u10 10) u74 74),Z1656,Z1656⟩,(R u56 (R u52 Z2865 52) 56),Z4066⟩,⟨⟨(R u21 Z1051 21),Z6774,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2117,Z7337,Z2117,Z2117⟩,Z3173,(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4858 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,Z6826,Z1111,Z1111⟩,⟨(R u44 Z2233 44),Z7402,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3205⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5360,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),Z6951,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2440 44),Z7675,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3380⟩,⟨⟨Z705,(R Z6030 u71 71),Z705,Z705⟩,⟨Z1549,(R Z7084 u71 71),Z1549,Z1549⟩,(R u37 Z2703 37),Z3753⟩,⟨⟨Z910,Z6572,Z910,Z910⟩,⟨Z1811,(R (R Z7233 u10 10) u74 74),Z1811,Z1811⟩,(R u121 Z2940 121),Z4254⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4911 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u85 85),Z6877,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z2316 101),Z7456,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3258⟩,⟨⟨(R u91 Z550 91),Z5409,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z7004,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2464,Z7803,Z2464,Z2464⟩,Z3475⟩,⟨⟨Z729,(R Z6126 u71 71),Z729,Z729⟩,⟨(R u91 Z1591 91),(R Z7142 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u56 Z2768 56),Z3873⟩,⟨⟨(R u91 Z970 91),Z6725,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7264 u10 10) u74 74),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 (R u27 Z3012 27) 57),Z4722⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4964,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z6902 u10 10) u74 74),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2362,Z7507,Z2362,Z2362⟩,(R u56 Z3279 56)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5751,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1470,Z7035,Z1470,Z1470⟩,(R u121 Z2523 121),Z3591⟩,⟨⟨Z780,(R (R Z6190 u10 10) u74 74),Z780,Z780⟩,⟨Z1641,(R Z7172 u71 71),Z1641,Z1641⟩,Z2832,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1026,(R (R Z6753 u10 10) u74 74),Z1026,Z1026⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7296,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z3132 121),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5029,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6926,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2409,Z7555,Z2409,Z2409⟩,(R Z3315 u120 120)⟩,⟨⟨Z669,Z5956,Z669,Z669⟩,⟨Z1515,(R Z7056 u71 71),Z1515,Z1515⟩,(R u52 Z2600 52),Z3666⟩,⟨⟨Z816,Z6270,Z816,Z816⟩,⟨(R u98 Z1752 98),(R (R Z7196 u10 10) u74 74),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u56 (R u52 Z2871 52) 56),Z4122⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6785,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7347,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3181,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1099 21),Z6794,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2211,Z7371,Z2211,Z2211⟩,Z3194⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5078 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6934,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2424,Z7565,Z2424,Z2424⟩,Z3326⟩,⟨⟨Z675,Z5966,Z675,Z675⟩,⟨Z1530,(R Z7063 u71 71),Z1530,Z1530⟩,(R Z2642 u116 116),Z3691⟩,⟨⟨(R Z827 u72 72),Z6354,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z7203 u10 10) u74 74),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u56 (R u52 Z2876 52) 56),Z4178⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4876 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,Z6853,Z1132,Z1132⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7409,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3210⟩,⟨⟨(R u1 Z424 1),(R Z5380 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1382 91),Z6973,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2446 44),Z7771,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3388⟩,⟨⟨Z713,Z6056,Z713,Z713⟩,⟨(R u27 Z1558 27),(R Z7109 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2720 21) 37),Z3811⟩,⟨⟨Z922,Z6654,Z922,Z922⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7240 u10 10) u74 74),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 Z2947 57),Z4350⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4926,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1150 21),(R Z6885 u71 71),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2329,Z7476,Z2329,Z2329⟩,Z3264⟩,⟨⟨Z560,Z5491,Z560,Z560⟩,⟨(R u91 Z1422 91),Z7013,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2475,Z7815,Z2475,Z2475⟩,Z3496⟩,⟨⟨Z753,(R Z6159 u71 71),Z753,Z753⟩,⟨Z1606,(R Z7149 u71 71),Z1606,Z1606⟩,Z2797,Z3882⟩,⟨⟨Z985,(R (R (R Z6731 u10 10) u71 71) u74 74),Z985,Z985⟩,⟨(R u37 Z1960 37),(R (R Z7271 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4999,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u56 Z1208 56),(R (R Z6909 u10 10) u74 74),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2374,Z7533,Z2374,Z2374⟩,Z3291⟩,⟨⟨(R Z639 u5 5),(R Z5771 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),(R (R (R Z7041 u10 10) u71 71) u74 74),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2541,Z3614⟩,⟨⟨Z789,(R (R Z6209 u10 10) u74 74),Z789,Z789⟩,⟨Z1648,(R (R Z7180 u10 10) u74 74),Z1648,Z1648⟩,(R (R Z2856 u103 103) u120 120),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R Z1038 u116 116),(R (R Z6761 u10 10) u74 74),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2093 121),Z7308,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3143 121),(R (R Z4762 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4838 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1103 21),Z6800,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2220 u108 108),Z7376,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3198⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5152 u36 36),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1344,Z6940,Z1344,Z1344⟩,⟨(R Z2432 u103 103),Z7654,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3355⟩,⟨⟨Z685,Z5999,Z685,Z685⟩,⟨Z1539,(R Z7073 u71 71),Z1539,Z1539⟩,(R u56 (R u52 Z2652 52) 56),Z3742⟩,⟨⟨(R u65 Z859 65),Z6382,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,(R (R Z7210 u10 10) u74 74),Z1765,Z1765⟩,(R u57 Z2929 57),Z4206⟩⟩,⟨⟨⟨Z35,(R (R Z4891 u8 8) u72 72),Z35,Z35⟩,⟨Z1136,Z6860,Z1136,Z1136⟩,⟨(R u37 Z2285 37),Z7429,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3234⟩,⟨⟨(R u65 Z450 65),Z5387,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z6980,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2450,Z7784,Z2450,Z2450⟩,Z3443⟩,⟨⟨(R Z720 u74 74),Z6082,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1571 27),(R Z7115 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 Z2738 101),Z3823⟩,⟨⟨Z931,(R Z6713 u71 71),Z931,Z931⟩,⟨(R u98 Z1857 98),(R (R Z7246 u10 10) u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2976 121),Z4502⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4930,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1160 21),(R Z6892 u71 71),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2353 u38 38),Z7482,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u44 Z585 44),Z5656,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1426 91),Z7024,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2482 u108 108),Z7841,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3524⟩,⟨⟨(R Z771 u71 71),(R (R Z6170 u10 10) u74 74),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1622,(R Z7161 u71 71),Z1622,Z1622⟩,(R Z2804 u102 102),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u52 Z1002 52),(R Z6740 u71 71),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1970 37),(R (R Z7282 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R Z5015 u36 36),Z177,Z177⟩,⟨Z1229,(R (R Z6915 u10 10) u74 74),Z1229,Z1229⟩,⟨(R Z2380 u102 102),Z7540,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3302⟩,⟨⟨(R Z644 u5 5),Z5789,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,(R (R (R Z7047 u10 10) u71 71) u74 74),Z1502,Z1502⟩,(R u98 Z2577 98),Z3644⟩,⟨⟨(R Z799 u8 8),(R (R Z6222 u10 10) u74 74),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1653,(R (R Z7186 u10 10) u74 74),Z1653,Z1653⟩,(R u56 Z2862 56),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u21 Z1043 21),Z6770,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u121 Z2106 121),Z7319,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3155,(R (R Z4772 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4852 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1107,Z6821,Z1107,Z1107⟩,⟨(R u44 Z2227 44),Z7389,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3202⟩,⟨⟨Z317,Z5210,Z317,Z317⟩,⟨(R Z1356 u74 74),Z6947,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2437,Z7662,Z2437,Z2437⟩,Z3375⟩,⟨⟨Z699,Z6024,Z699,Z699⟩,⟨Z1546,(R Z7080 u71 71),Z1546,Z1546⟩,(R u56 (R u52 Z2660 52) 56),Z3749⟩,⟨⟨Z904,Z6460,Z904,Z904⟩,⟨Z1791,(R (R Z7229 u10 10) u74 74),Z1791,Z1791⟩,(R u121 Z2933 121),Z4242⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4904,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z6872,Z1140,Z1140⟩,⟨(R u101 Z2310 101),Z7439,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3246⟩,⟨⟨(R u91 Z544 91),Z5400,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),Z6990,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2454 44),Z7789,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3469⟩,⟨⟨Z724,(R (R (R Z6104 u10 10) u71 71) u74 74),Z724,Z724⟩,⟨(R u91 Z1585 91),(R Z7137 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 Z2755 56),Z3861⟩,⟨⟨Z935,Z6719,Z935,Z935⟩,⟨(R u37 Z1882 37),(R (R Z7260 u10 10) u74 74),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2980 121),(R Z4562 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4957,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R Z6899 u71 71),Z1181,Z1181⟩,⟨Z2358,Z7503,Z2358,Z2358⟩,Z3274⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5736,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),Z7029,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2487 u108 108),Z3572⟩,⟨⟨(R Z776 u71 71),(R (R Z6186 u10 10) u74 74),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1629,(R Z7166 u71 71),Z1629,Z1629⟩,(R u56 Z2811 56),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z6749 u10 10) u74 74),Z1016,Z1016⟩,⟨Z2011,(R (R Z7290 u10 10) u74 74),Z2011,Z2011⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5021,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6921,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2403,Z7545,Z2403,Z2403⟩,(R Z3311 u120 120)⟩,⟨⟨Z665,Z5851,Z665,Z665⟩,⟨Z1510,(R (R (R Z7052 u10 10) u71 71) u74 74),Z1510,Z1510⟩,(R u98 Z2587 98),Z3661⟩,⟨⟨Z804,Z6238,Z804,Z804⟩,⟨Z1657,(R (R Z7191 u10 10) u74 74),Z1657,Z1657⟩,(R u56 (R u52 Z2866 52) 56),Z4078⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6776,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2118 44),Z7338,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3174,(R (R Z4784 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,Z6830,Z1112,Z1112⟩,⟨(R u44 Z2235 44),Z7403,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3206⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5375 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),Z6954,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2441 44),Z7676,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3382⟩,⟨⟨Z706,(R (R Z6034 u10 10) u74 74),Z706,Z706⟩,⟨Z1550,(R Z7086 u71 71),Z1550,Z1550⟩,(R u37 Z2708 37),Z3754⟩,⟨⟨Z913,Z6578,Z913,Z913⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7235 u10 10) u74 74),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2942 121),Z4258⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4914,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1145 u85 85),Z6881,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z2317 101),Z7458,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3259⟩,⟨⟨(R u91 Z554 91),(R Z5464 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),Z7006,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2465,Z7805,Z2465,Z2465⟩,Z3488⟩,⟨⟨Z732,(R Z6136 u71 71),Z732,Z732⟩,⟨(R u91 Z1592 91),(R Z7143 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2778 u38 38),Z3875⟩,⟨⟨(R u91 Z971 91),Z6726,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R (R Z7266 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4968,Z141,Z141⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z6903 u10 10) u74 74),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2365,Z7513,Z2365,Z2365⟩,(R u56 Z3281 56)⟩,⟨⟨Z618,(R Z5761 u36 36),Z618,Z618⟩,⟨Z1476,Z7036,Z1476,Z1476⟩,(R u121 Z2525 121),Z3598⟩,⟨⟨Z781,(R (R Z6201 u10 10) u74 74),Z781,Z781⟩,⟨Z1642,(R (R Z7173 u10 10) u74 74),Z1642,Z1642⟩,Z2843,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z1027,(R (R Z6755 u10 10) u74 74),Z1027,Z1027⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z7299,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,(R u121 Z3136 121),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5033,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6927,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2411,Z7556,Z2411,Z2411⟩,(R Z3316 u120 120)⟩,⟨⟨Z670,(R Z5958 u71 71),Z670,Z670⟩,⟨Z1524,(R Z7057 u71 71),Z1524,Z1524⟩,Z2632,Z3668⟩,⟨⟨Z819,Z6274,Z819,Z819⟩,⟨(R u98 Z1753 98),(R (R Z7197 u10 10) u74 74),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u56 (R u52 Z2872 52) 56),Z4146⟩,⟨⟨Z1095,Z6787,Z1095,Z1095⟩,⟨Z2170,Z7362,Z2170,Z2170⟩,Z3186,(R (R Z4793 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4826 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1100 21),Z6795,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2214,Z7372,Z2214,Z2214⟩,Z3195⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5082,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6935,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2427,Z7566,Z2427,Z2427⟩,Z3351⟩,⟨⟨Z679,Z5986,Z679,Z679⟩,⟨Z1534,(R Z7067 u71 71),Z1534,Z1534⟩,(R Z2644 u116 116),Z3692⟩,⟨⟨(R Z828 u72 72),Z6366,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z7206 u10 10) u74 74),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u56 (R u52 Z2877 52) 56),Z4182⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4880 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,Z6855,Z1133,Z1133⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7410,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3211⟩,⟨⟨(R Z429 u10 10),(R Z5381 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1383 91),Z6976,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2447 44),Z7773,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3390⟩,⟨⟨Z717,Z6058,Z717,Z717⟩,⟨(R u27 Z1559 27),(R Z7110 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2729 101),Z3814⟩,⟨⟨Z924,Z6678,Z924,Z924⟩,⟨(R u98 Z1845 98),(R (R Z7242 u10 10) u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2973 121),Z4390⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4927 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1151 21),(R Z6886 u71 71),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2350 u38 38),Z7477,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3265⟩,⟨⟨Z565,Z5591,Z565,Z565⟩,⟨(R u91 Z1423 91),Z7014,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2476,Z7834,Z2476,Z2476⟩,Z3517⟩,⟨⟨Z754,(R Z6162 u71 71),Z754,Z754⟩,⟨Z1618,(R Z7151 u71 71),Z1618,Z1618⟩,(R (R Z2800 u102 102) u120 120),Z3883⟩,⟨⟨Z989,(R Z6734 u71 71),Z989,Z989⟩,⟨(R u37 Z1961 37),(R (R Z7278 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5005,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 Z1214 56),(R (R Z6911 u10 10) u74 74),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2376 u102 102),Z7534,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3293⟩,⟨⟨(R Z640 u5 5),(R Z5776 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),(R (R (R Z7042 u10 10) u71 71) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u52 Z2554 52),Z3619⟩,⟨⟨Z790,(R (R Z6210 u10 10) u74 74),Z790,Z790⟩,⟨Z1650,(R (R Z7182 u10 10) u74 74),Z1650,Z1650⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R Z1039 u116 116),(R (R Z6762 u10 10) u74 74),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2096 121),Z7311,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3144 121),(R (R Z4765 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4847 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1104 21),Z6803,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2221 u108 108),Z7383,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3199⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5154 u36 36),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1351,Z6941,Z1351,Z1351⟩,⟨(R Z2434 u103 103),Z7655,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3359⟩,⟨⟨Z686,Z6000,Z686,Z686⟩,⟨Z1540,(R Z7074 u71 71),Z1540,Z1540⟩,(R u56 (R u52 Z2654 52) 56),Z3743⟩,⟨⟨(R u65 Z866 65),Z6390,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1786 u36 36),(R (R Z7212 u10 10) u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2930 121),Z4210⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4895 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,Z6861,Z1137,Z1137⟩,⟨(R u37 Z2291 37),Z7431,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3239⟩,⟨⟨(R Z455 u74 74),Z5390,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1388 91),Z6981,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2451,Z7785,Z2451,Z2451⟩,Z3446⟩,⟨⟨Z721,Z6084,Z721,Z721⟩,⟨(R u27 Z1572 27),(R Z7119 u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2740 101),Z3824⟩,⟨⟨Z932,(R (R Z6714 u10 10) u74 74),Z932,Z932⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7247 u10 10) u74 74),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z2977 121),Z4526⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4934,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),(R Z6895 u71 71),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2354 u38 38),Z7486,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3271⟩,⟨⟨Z596,Z5691,Z596,Z596⟩,⟨(R u91 Z1427 91),Z7025,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2483 u108 108),Z7846,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3525⟩,⟨⟨(R Z772 u71 71),(R (R Z6174 u10 10) u74 74),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1625,(R Z7162 u71 71),Z1625,Z1625⟩,(R (R Z2805 u102 102) u120 120),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u52 Z1004 52),(R Z6743 u71 71),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1971 37),(R (R Z7284 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3100 u116 116),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z5018 u36 36),Z187,Z187⟩,⟨(R Z1248 u72 72),(R (R Z6916 u10 10) u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2381 u102 102),Z7541,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3303⟩,⟨⟨Z651,Z5793,Z651,Z651⟩,⟨Z1504,(R (R (R Z7048 u10 10) u71 71) u74 74),Z1504,Z1504⟩,(R u98 Z2584 98),Z3645⟩,⟨⟨(R Z801 u8 8),(R (R Z6224 u10 10) u74 74),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1654,(R (R Z7187 u10 10) u74 74),Z1654,Z1654⟩,(R u56 Z2863 56),Z4050⟩,⟨⟨(R u21 Z1044 21),Z6771,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2109 121),Z7334,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3158,(R (R Z4773 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4856 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,Z6823,Z1109,Z1109⟩,⟨(R u44 Z2229 44),Z7390,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3203⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5230,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1357 u74 74),Z6948,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2438,Z7664,Z2438,Z2438⟩,Z3376⟩,⟨⟨Z700,Z6026,Z700,Z700⟩,⟨Z1547,(R Z7081 u71 71),Z1547,Z1547⟩,(R u56 (R u52 Z2665 52) 56),Z3750⟩,⟨⟨Z906,Z6464,Z906,Z906⟩,⟨Z1799,(R (R Z7230 u10 10) u74 74),Z1799,Z1799⟩,(R u121 Z2934 121),Z4246⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4906,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,Z6873,Z1141,Z1141⟩,⟨(R u101 Z2311 101),Z7453,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3251⟩,⟨⟨(R u91 Z546 91),Z5403,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1392 91),Z7001,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2455,Z7790,Z2455,Z2455⟩,Z3470⟩,⟨⟨Z726,(R Z6112 u71 71),Z726,Z726⟩,⟨(R u91 Z1586 91),(R Z7139 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 Z2764 56),Z3866⟩,⟨⟨(R u27 Z941 27),Z6722,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),(R (R Z7262 u10 10) u74 74),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2981 121),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4959,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,(R Z6900 u71 71),Z1183,Z1183⟩,⟨Z2359,Z7504,Z2359,Z2359⟩,(R u56 Z3275 56)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5737,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1447,Z7030,Z1447,Z1447⟩,(R u121 Z2516 121),Z3574⟩,⟨⟨Z777,(R (R Z6187 u10 10) u74 74),Z777,Z777⟩,⟨Z1631,(R Z7170 u71 71),Z1631,Z1631⟩,(R u56 Z2813 56),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z6750 u10 10) u74 74),Z1018,Z1018⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7291 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z3106 57),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5022,Z191,Z191⟩,⟨(R (R Z1252 u72 72) u120 120),Z6923,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2404,Z7552,Z2404,Z2404⟩,(R Z3312 u120 120)⟩,⟨⟨Z666,Z5854,Z666,Z666⟩,⟨Z1511,(R Z7053 u71 71),Z1511,Z1511⟩,(R Z2589 u116 116),Z3663⟩,⟨⟨Z807,Z6250,Z807,Z807⟩,⟨Z1658,(R (R Z7193 u10 10) u74 74),Z1658,Z1658⟩,(R u56 Z2869 56),(R Z4082 u36 36)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6777,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u98 Z2148 98),Z7340,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3178,(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1113,Z6833,Z1113,Z1113⟩,⟨(R u44 Z2236 44),Z7405,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3207⟩,⟨⟨(R Z326 u5 5),(R Z5376 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1379 91),Z6956,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2442 44),Z7699,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3384⟩,⟨⟨Z707,(R (R Z6036 u10 10) u74 74),Z707,Z707⟩,⟨Z1551,(R Z7087 u71 71),Z1551,Z1551⟩,(R u37 (R u21 Z2710 21) 37),Z3756⟩,⟨⟨Z916,Z6582,Z916,Z916⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7236 u10 10) u74 74),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2943 121),Z4314⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4918,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1146 u85 85),Z6882,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2320 101),Z7463,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3260⟩,⟨⟨(R u91 Z555 91),(R Z5470 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),Z7007,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2469,Z7807,Z2469,Z2469⟩,Z3489⟩,⟨⟨Z733,(R Z6146 u71 71),Z733,Z733⟩,⟨(R u91 Z1596 91),(R Z7144 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2784,Z3879⟩,⟨⟨(R u91 Z973 91),Z6728,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1902 101),(R (R Z7267 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4969 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z6905 u10 10) u74 74),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2367,Z7519,Z2367,Z2367⟩,(R u56 Z3282 56)⟩,⟨⟨Z621,(R Z5763 u36 36),Z621,Z621⟩,⟨Z1483,(R (R (R Z7037 u10 10) u71 71) u74 74),Z1483,Z1483⟩,(R u121 Z2529 121),Z3602⟩,⟨⟨Z783,(R (R Z6202 u10 10) u74 74),Z783,Z783⟩,⟨Z1643,(R (R Z7174 u10 10) u74 74),Z1643,Z1643⟩,Z2845,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z6756 u10 10) u74 74),Z1029,Z1029⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7301,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,(R u121 Z3137 121),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5039,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6929,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2414,Z7558,Z2414,Z2414⟩,Z3317⟩,⟨⟨Z671,(R (R Z5962 u10 10) u74 74),Z671,Z671⟩,⟨Z1525,(R Z7059 u71 71),Z1525,Z1525⟩,Z2633,Z3670⟩,⟨⟨(R Z824 u72 72),Z6282,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u98 Z1754 98),(R (R Z7199 u10 10) u74 74),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u56 Z2873 56),(R Z4150 u36 36)⟩,⟨⟨(R u21 Z1096 21),Z6788,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z2175 44),Z7365,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3187,(R (R Z4794 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4827 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1101 21),Z6797,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2217 u108 108),Z7374,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3196⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5085,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1318,Z6937,Z1318,Z1318⟩,⟨(R Z2429 u103 103),Z7640,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3352⟩,⟨⟨Z680,Z5997,Z680,Z680⟩,⟨Z1535,(R Z7068 u71 71),Z1535,Z1535⟩,(R Z2645 u116 116),Z3696⟩,⟨⟨(R Z829 u72 72),Z6368,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7207 u10 10) u74 74),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u56 (R u52 Z2878 52) 56),Z4194⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4886 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,Z6857,Z1134,Z1134⟩,⟨Z2276,Z7425,Z2276,Z2276⟩,Z3219⟩,⟨⟨(R u65 Z443 65),Z5382,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),Z6977,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2448 44),Z7775,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3403⟩,⟨⟨(R Z718 u74 74),Z6070,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1560 27),(R Z7112 u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2732 101),Z3816⟩,⟨⟨Z927,Z6680,Z927,Z927⟩,⟨(R u98 Z1848 98),(R (R Z7243 u10 10) u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2974 121),Z4394⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4928,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1152 21),(R Z6889 u71 71),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2351 u38 38),Z7478,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u44 Z574 44),Z5601,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1424 91),Z7015,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2477,Z7836,Z2477,Z2477⟩,Z3519⟩,⟨⟨Z757,(R Z6164 u71 71),Z757,Z757⟩,⟨Z1620,(R Z7158 u71 71),Z1620,Z1620⟩,(R (R Z2802 u102 102) u120 120),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u52 Z993 52),(R Z6736 u71 71),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u37 Z1962 37),(R (R Z7280 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3052,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5013 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u56 Z1219 56),(R (R Z6912 u10 10) u74 74),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2377 u102 102),Z7536,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3294⟩,⟨⟨(R Z642 u5 5),(R Z5780 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R (R (R Z7044 u10 10) u71 71) u74 74),Z1500,Z1500⟩,(R u98 Z2573 98),Z3620⟩,⟨⟨Z796,(R (R Z6211 u10 10) u74 74),Z796,Z796⟩,⟨Z1651,(R (R Z7183 u10 10) u74 74),Z1651,Z1651⟩,(R Z2858 u103 103),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),(R (R Z6763 u10 10) u74 74),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2100 121),Z7312,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3149 121),(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1105 21),Z6805,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2224 44),Z7385,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3200⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5175,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1354 u74 74),Z6943,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2435,Z7657,Z2435,Z2435⟩,Z3372⟩,⟨⟨Z687,Z6010,Z687,Z687⟩,⟨Z1541,(R Z7076 u71 71),Z1541,Z1541⟩,(R u52 Z2656 52),Z3745⟩,⟨⟨(R Z878 u85 85),Z6394,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1787 u36 36),(R (R Z7213 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2931 121),(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4902 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,Z6869,Z1138,Z1138⟩,⟨(R u101 Z2304 101),Z7435,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3240⟩,⟨⟨(R u27 Z518 27),Z5394,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),Z6983,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2452 44),Z7786,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3447⟩,⟨⟨(R Z722 u74 74),Z6098,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1580 91),(R Z7122 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2748 u85 85),Z3835⟩,⟨⟨Z933,Z6715,Z933,Z933⟩,⟨(R u37 Z1879 37),(R (R Z7257 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2978 121),Z4542⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4942 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1164 21),(R Z6896 u71 71),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2355 u38 38),Z7487,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u56 Z3272 56)⟩,⟨⟨Z608,Z5705,Z608,Z608⟩,⟨(R u91 Z1428 91),Z7026,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2484 u108 108),Z7847,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3539⟩,⟨⟨(R Z774 u71 71),(R (R Z6178 u10 10) u74 74),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1626,(R Z7164 u71 71),Z1626,Z1626⟩,Z2806,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u52 Z1005 52),(R Z6745 u71 71),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1973 37),(R (R Z7285 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3101 u108 108),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5019 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1249 u120 120),Z6917,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2382,Z7543,Z2382,Z2382⟩,Z3306⟩,⟨⟨Z654,Z5799,Z654,Z654⟩,⟨Z1505,(R (R (R Z7050 u10 10) u71 71) u74 74),Z1505,Z1505⟩,Z2585,Z3647⟩,⟨⟨(R Z802 u8 8),(R (R Z6226 u10 10) u74 74),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1655,(R (R Z7188 u10 10) u74 74),Z1655,Z1655⟩,(R u56 (R u52 Z2864 52) 56),Z4054⟩,⟨⟨(R u21 Z1046 21),Z6773,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z2112 u97 97),Z7335,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3172,(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4857 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,Z6824,Z1110,Z1110⟩,⟨(R u44 Z2230 44),Z7399,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3204⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5234,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1358 u74 74),Z6950,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2439,Z7673,Z2439,Z2439⟩,Z3378⟩,⟨⟨Z701,Z6028,Z701,Z701⟩,⟨Z1548,(R Z7083 u71 71),Z1548,Z1548⟩,Z2700,Z3752⟩,⟨⟨Z908,Z6570,Z908,Z908⟩,⟨Z1801,(R (R Z7232 u10 10) u74 74),Z1801,Z1801⟩,(R u121 Z2939 121),Z4250⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4910,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1142 u85 85),Z6875,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2313 101),Z7455,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3257⟩,⟨⟨(R u91 Z548 91),Z5405,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z7003,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2463,Z7794,Z2463,Z2463⟩,Z3472⟩,⟨⟨Z728,(R Z6114 u71 71),Z728,Z728⟩,⟨(R u91 Z1590 91),(R Z7140 u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 Z2766 56),Z3868⟩,⟨⟨(R u91 Z967 91),Z6723,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),(R (R Z7263 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2982 121),Z4662⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4963,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z6901 u10 10) u74 74),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2361,Z7506,Z2361,Z2361⟩,Z3277⟩,⟨⟨(R Z616 u108 108),Z5750,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u21 Z1455 21),Z7034,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u121 Z2519 121),Z3575⟩,⟨⟨Z778,(R (R Z6188 u10 10) u74 74),Z778,Z778⟩,⟨Z1640,(R Z7171 u71 71),Z1640,Z1640⟩,(R u56 Z2815 56),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z6752 u10 10) u74 74),Z1021,Z1021⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z7292 u10 10) u74 74),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,(R u57 Z3112 57),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5026,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6924,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2406,Z7554,Z2406,Z2406⟩,(R Z3314 u120 120)⟩,⟨⟨Z668,Z5954,Z668,Z668⟩,⟨Z1513,(R Z7054 u71 71),Z1513,Z1513⟩,Z2594,Z3665⟩,⟨⟨Z815,Z6258,Z815,Z815⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7194 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 (R u52 Z2870 52) 56),Z4094⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6784,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u98 Z2160 98),Z7341,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3180,(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z6850,Z1114,Z1114⟩,⟨(R u44 Z2239 44),Z7406,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3208⟩,⟨⟨Z406,(R Z5377 u36 36),Z406,Z406⟩,⟨(R u91 Z1380 91),Z6957,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2443,Z7721,Z2443,Z2443⟩,Z3385⟩,⟨⟨Z711,Z6044,Z711,Z711⟩,⟨Z1552,(R Z7090 u71 71),Z1552,Z1552⟩,(R u37 (R u21 Z2716 21) 37),Z3757⟩,⟨⟨Z920,Z6584,Z920,Z920⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7237 u10 10) u74 74),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2944 121),Z4326⟩⟩,⟨⟨⟨Z88,Z4922,Z88,Z88⟩,⟨Z1148,Z6883,Z1148,Z1148⟩,⟨(R u101 Z2322 101),Z7467,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3262⟩,⟨⟨(R u91 Z557 91),Z5474,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z7008,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2470,Z7810,Z2470,Z2470⟩,Z3491⟩,⟨⟨Z739,(R Z6150 u71 71),Z739,Z739⟩,⟨(R u91 Z1597 91),(R Z7146 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2786,Z3880⟩,⟨⟨(R u91 Z977 91),Z6729,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R Z7269 u10 10) u74 74),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4993,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1201,(R (R Z6906 u10 10) u74 74),Z1201,Z1201⟩,⟨Z2368,Z7520,Z2368,Z2368⟩,Z3283⟩,⟨⟨Z622,(R Z5765 u36 36),Z622,Z622⟩,⟨(R Z1494 u85 85),(R (R (R Z7038 u10 10) u71 71) u74 74),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2532 121),Z3603⟩,⟨⟨Z784,(R (R Z6203 u10 10) u74 74),Z784,Z784⟩,⟨Z1646,(R (R Z7176 u10 10) u74 74),Z1646,Z1646⟩,(R (R Z2853 u103 103) u120 120),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R Z6758 u10 10) u74 74),Z1032,Z1032⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z7302,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,(R u121 Z3138 121),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5054,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6931,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2415,Z7560,Z2415,Z2415⟩,Z3319⟩,⟨⟨Z673,(R (R Z5963 u10 10) u74 74),Z673,Z673⟩,⟨Z1528,(R Z7060 u71 71),Z1528,Z1528⟩,Z2639,Z3689⟩,⟨⟨(R Z825 u72 72),Z6286,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u98 Z1758 98),(R (R Z7200 u10 10) u74 74),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u56 Z2874 56),Z4154⟩,⟨⟨(R u21 Z1097 21),Z6790,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2207,Z7367,Z2207,Z2207⟩,Z3192,(R (R Z4796 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24157 ok24157)
