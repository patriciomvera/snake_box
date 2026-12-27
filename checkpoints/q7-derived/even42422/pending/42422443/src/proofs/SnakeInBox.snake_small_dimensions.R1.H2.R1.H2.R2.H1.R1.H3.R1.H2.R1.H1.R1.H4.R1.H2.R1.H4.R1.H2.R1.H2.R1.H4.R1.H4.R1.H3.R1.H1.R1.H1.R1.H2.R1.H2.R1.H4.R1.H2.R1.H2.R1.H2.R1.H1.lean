import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s33422 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 53328528777241) (lf 702645111196188696) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714816837451367415836) (lf 1071946878650048548) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772459235) (lf 7674728324857902694426) (lf 15772459235) (lf 15772459235))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920724719606218145828) (lf 7084360464600666636328) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115288670369) (lf 891789696731021320) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856929839) (lf 7674737355146901635140) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117110136316053) (lf 107212585173016) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071961176664227982) (lf 135802839924744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738445) (lf 936857579513495560) (lf 14832738445) (lf 14832738445)) (lf 2056315)) (node (node (lf 33537319477269) (lf 954846693550620696) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564857) (lf 792714901700608020) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 7674584203072756809742) (lf 14430134471) (lf 14430134471)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 725166411895472272) (lf 783709906099617816) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 139100905906333) (lf 1071955129416925232) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 7305757417884556427296) (lf 16443547845) (lf 16443547845))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7181131811) (lf 9298023798844391161900) (lf 7181131811) (lf 7181131811)) (node (lf 1026937276964839618) (lf 720657306387382280) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129856716849)) (node (node (lf 14429642899) (lf 954870334929666092) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526737) (lf 806222408020246540) (lf 97318524526737) (lf 97318524526737)) (node (lf 1958095) (lf 8781316788803793485836) (lf 1958095) (lf 1958095)) (lf 14020088513050675216444)) (node (node (lf 103914386186381) (lf 783713206245113886) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825639465) (lf 806232304564568090) (lf 3825639465) (lf 3825639465)) (node (lf 8255152219) (lf 8781541969884674048014) (lf 8255152219) (lf 8255152219)) (lf 3326223))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (node (lf 55528894308389) (lf 6862963500321660567580) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 1112503470323793988) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 7305793448880598712356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 936836693155233932) (lf 86871083409438) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538124849165) (lf 135800423866400) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436399625) (lf 990876586591076360) (lf 5436399625) (lf 5436399625)) (lf 2056403)) (node (node (lf 101715631349909) (lf 107214866743354) (lf 101715631349909) (lf 101715631349909)) (node (lf 417827) (lf 1112519959240359948) (lf 417827) (lf 417827)) (node (lf 14698602707) (lf 6936768482219049484300) (lf 14698602707) (lf 14698602707)) (lf 1720444884832141374)) (node (node (lf 8117414157133615939724) (lf 954857688666898476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228358203) (lf 1071941381091909658) (lf 4228358203) (lf 4228358203)) (node (lf 68725718556701) (lf 7674638249566820237332) (lf 68725718556701) (lf 68725718556701)) (lf 3244315))) (node (node (node (lf 1188972293469052934) (lf 3342685) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8412526037914533249156) (lf 864776897878818844) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 990906279244038224) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2056427) (lf 8117450194722365145136) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 116561319952468) (lf 14161207443) (lf 14161207443)) (node (lf 3154436111) (lf 98416625664008) (lf 3154436111) (lf 3154436111)) (node (lf 1794255) (lf 1071946878649925640) (lf 1794255) (lf 1794255)) (lf 16980549845)) (node (node (lf 8043492070650799079562) (lf 1144030866671910996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134702859460773) (lf 891790796242968590) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804037) (lf 8117504218126684389388) (lf 14832804037) (lf 14832804037)) (lf 2064576)) (node (node (lf 10805829783) (lf 1026922979286351930) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026781) (lf 990890335050367008) (lf 35738222026781) (lf 35738222026781)) (node (lf 17114554527) (lf 6936696432321592819738) (lf 17114554527) (lf 17114554527)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 10625756950164884652056) (lf 7084261376612771282968) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187741) (lf 1112492473865175088) (lf 106115557187741) (lf 106115557187741)) (node (lf 64328208785445) (lf 8117459189826991996954) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 25840603750407) (lf 3539313) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879653543) (lf 92367030583336) (lf 11879653543) (lf 11879653543)) (node (lf 7121298999747529801888) (lf 666610811518697480) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856700463) (lf 8781587035567761784900) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822230220957885309074) (lf 878304192388087836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688745) (lf 135802974158856) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449747535) (lf 1071971067906097160) (lf 7449747535) (lf 7449747535)) (lf 17114833147)) (node (node (lf 51131384602653) (lf 756690508969213980) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564851) (lf 882803943187972116) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 7305703364793423233038) (lf 14430036119) (lf 14430036119)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 864779649611399312) (lf 864774697781821464) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 9298023808194401632412) (lf 891816092325429308) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443547813) (lf 7674728328156437577760) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600842271574514024582) (lf 3416479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1342130966965354530) (lf 7084387492795500675124) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8412670172895966150788) (lf 882786895388639240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317723467824)) (node (node (lf 1253401) (lf 1135014320159031342) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 806232303625043980) (lf 106114751766697) (lf 106114751766697)) (node (lf 7584096337) (lf 7231817308207136849932) (lf 7584096337) (lf 7584096337)) (lf 16980599005)) (node (node (lf 103914654638229) (lf 783718703803252776) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543129) (lf 792718200235491354) (lf 4362543129) (lf 4362543129)) (node (lf 1810651) (lf 6936669407425293664276) (lf 1810651) (lf 1810651)) (lf 3227925))) (node (node (node (lf 4764852231) (lf 3342673) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927599370608674) (lf 6641611578635998052380) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 1112519962998456388) (lf 12953575583) (lf 12953575583)) (node (lf 15436906664) (lf 7674737337554715590692) (lf 15436906664) (lf 15436906664))) (node (node (lf 936845490254913676) (lf 107213659177000) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 103915728511117) (lf 135803645329459) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 846764694902669320) (lf 745551) (lf 745551)) (lf 1728691)) (node (node (lf 828750302635278484) (lf 1135014320964337722) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466531) (lf 806229005224329230) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 8117360102938608271372) (lf 51132995625029) (lf 51132995625029)) (lf 17114816703)) (node (node (lf 18144022454287) (lf 810743600102408238) (lf 18144022454287) (lf 18144022454287)) (node (lf 8254873627) (lf 792721498770374688) (lf 8254873627) (lf 8254873627)) (node (lf 12839492372788973043740) (lf 8117414150532183326740) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3359007))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 6912548903) (lf 6862963501421172195358) (lf 6912548903) (lf 6912548903)) (node (lf 11806208974138999439392) (lf 1071971068510322768) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15772459181) (lf 8781541988576371720240) (lf 15772459181) (lf 15772459181))) (node (node (lf 29138736029715) (lf 126456924602470) (lf 29138736029715) (lf 29138736029715)) (node (lf 91277957943850287122137102) (lf 87968916439048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925315) (lf 936845484885409800) (lf 1925315) (lf 1925315)) (lf 16443416757)) (node (node (lf 1286173) (lf 125357412712548) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759956) (lf 936847138313863182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 7674512145478718750734) (lf 14295802005) (lf 14295802005)) (lf 3260675)) (node (node (lf 87421577519247) (lf 1026926277821235264) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 806241101328810020) (lf 68723570860085) (lf 68723570860085)) (node (lf 139652608213150) (lf 8117288053041151606810) (lf 139652608213150) (lf 139652608213150)) (lf 3506473)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 9297870665461944008728) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021037) (lf 891811144321777712) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789637) (lf 7305649331493499338784) (lf 15369789637) (lf 15369789637))) (node (node (lf 1216014783430770703) (lf 3252619) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416589993) (lf 6862999537914772619308) (lf 12416589993) (lf 12416589993)) (node (lf 1614019) (lf 792711602964119560) (lf 1614019) (lf 1614019)) (node (lf 110621361574202983892762670) (lf 8781641079862801956934) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1677910035) (lf 107212853608476) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446957) (lf 135803645329416) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 7674485122781442850828) (lf 7449731087) (lf 7449731087)) (lf 17114816747)) (node (node (lf 51131384569869) (lf 837755302262030364) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564823) (lf 936830091722645524) (lf 1564823) (lf 1564823)) (node (lf 1753300) (lf 7674692289463813898254) (lf 1753300) (lf 1753300)) (lf 3260685))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 83570937692184) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 1112503469786923068) (lf 4362592315) (lf 4362592315)) (node (lf 61029808365639) (lf 8117459193125526880288) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 97317584773263) (lf 3383707) (lf 97317584773263) (lf 97317584773263)) (node (lf 4094042157) (lf 98964100350004) (lf 4094042157) (lf 4094042157)) (node (lf 98531217821735768159698950) (lf 1071938082556772360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 811059)) (node (node (lf 31337759285257) (lf 954870335466537012) (lf 31337759285257) (lf 31337759285257)) (node (lf 864788446912544936) (lf 882803942651101196) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912791199888) (lf 6936696424625011425292) (lf 114912791199888) (lf 114912791199888)) (lf 2072797)) (node (node (lf 121508719763613) (lf 954855489643642920) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120639513) (lf 1112492472388780058) (lf 8120639513) (lf 8120639513)) (node (lf 1794259) (lf 7305631310497920057364) (lf 1794259) (lf 1794259)) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 125905692598437) (lf 810733701276532764) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 1112503470458011718) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 8781587017975575740452) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 95667175841838) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 135799081369608) (lf 12684992677) (lf 12684992677)) (node (lf 876635) (lf 990879885126008840) (lf 876635) (lf 876635)) (lf 8121131093)) (node (node (lf 10404368998033204142098) (lf 107215269527616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93091568025198314593337380) (lf 738668407637180430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 8117414146134136815628) (lf 51132995510293) (lf 51132995510293)) (lf 17114816751)) (node (node (lf 10551681742394114621454) (lf 95667176079406) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 855787295844221082) (lf 882803943993278496) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053652125) (lf 8781532965983954173972) (lf 139103053652125) (lf 139103053652125)) (lf 3178785))) (node (node (node (lf 147337511141389) (lf 3424613) (lf 147337511141389) (lf 147337511141389)) (node (lf 11745419427) (lf 837756400163045406) (lf 11745419427) (lf 11745419427)) (node (lf 12953575601) (lf 639588113840177160) (lf 12953575601) (lf 12953575601)) (node (lf 16980222125) (lf 7674728343549600366652) (lf 16980222125) (lf 16980222125))) (node (node (lf 46732801155093) (lf 138548129915004) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221903) (lf 135800692178952) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432133) (lf 891816085010481160) (lf 14027432133) (lf 14027432133)) (lf 974951)) (node (node (lf 51129505521691) (lf 13087211632) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 1071934784022142990) (lf 516153) (lf 516153)) (node (lf 134705007206549) (lf 7305604285601620901902) (lf 134705007206549) (lf 134705007206549)) (lf 3416479)) (node (node (lf 12819095707) (lf 117657408634966) (lf 12819095707) (lf 12819095707)) (node (lf 35738221977645) (lf 1112496871106445348) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 7231916395095520575514) (lf 53332555735073) (lf 53332555735073)) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 774702705234247704) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472885) (lf 1112503468981616688) (lf 139101174472885) (lf 139101174472885)) (node (lf 125909316706469) (lf 7231916398394055458848) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959791651) (lf 7084387488397454164012) (lf 3959791651) (lf 3959791651)) (node (lf 1613893) (lf 936826793187459080) (lf 1613893) (lf 1613893)) (lf 1076488969238724782)) (node (node (lf 10268893331) (lf 1135014319756378152) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678124) (lf 135804450734088) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448463) (lf 6936642381429482881036) (lf 14027448463) (lf 14027448463)) (lf 16846119099)) (node (node (lf 121506840682651) (lf 85771571560476) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023575) (lf 990890334245060628) (lf 2023575) (lf 2023575)) (node (lf 1753240) (lf 8117450176030667472910) (lf 1753240) (lf 1753240)) (lf 3211535))) (node (node (node (lf 882795696851353733) (lf 3195211) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 29139809902627) (lf 7084306414808068325404) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228341807) (lf 1071960077420576828) (lf 4228341807) (lf 4228341807)) (node (lf 16040911047) (lf 7231916400593078714404) (lf 16040911047) (lf 16040911047))) (node (node (lf 114909770817677) (lf 107212585435160) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094009357) (lf 105561170116672) (lf 4094009357) (lf 4094009357)) (node (lf 1035945575395639430) (lf 846761396367736840) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007267)) (node (node (lf 10330428900450345598984) (lf 107214464286772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864788446778294416) (lf 1112503466565697548) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5839151123) (lf 8781370831999322030092) (lf 5839151123) (lf 5839151123)) (lf 16980549821)) (node (node (lf 121508719730829) (lf 783720902826508332) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526441) (lf 936833390257528858) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 7674584206371291693076) (lf 16846119067) (lf 16846119067)) (lf 3490073))) (node (node (node (lf 891803995751956615) (lf 3178845) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 125906229436549) (lf 7084387479601361141788) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 1071965574978715718) (lf 1581121) (lf 1581121)) (node (lf 876643) (lf 8117414165925346115632) (lf 876643) (lf 876643))) (node (node (lf 10134659219) (lf 107214867136570) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 81367283171336) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 882795691481792520) (lf 1794253) (lf 1794253)) (lf 8389566517)) (node (node (lf 102815008792731) (lf 1026937276360065108) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 846754799298174990) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 8781532961585907662860) (lf 14295916693) (lf 14295916693)) (lf 17047716032)) (node (node (lf 88521357615247) (lf 864790094165835828) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372998078618) (lf 936836688792412192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135028616763637916) (lf 8117504222524730900500) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178789))) (node (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 6420241649148895789096) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559225) (lf 738667307118723080) (lf 12953559225) (lf 12953559225)) (node (lf 138554170245292) (lf 8117459208518689669180) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 10182981059645553156114) (lf 878287699444989976) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1071961176731410598) (lf 103358119960584) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832738501) (lf 891820483057057800) (lf 14832738501) (lf 14832738501)) (lf 2023639)) (node (node (lf 33537051025421) (lf 756688309945958424) (lf 33537051025421) (lf 33537051025421)) (node (lf 417815) (lf 720657307662549012) (lf 417815) (lf 417815)) (node (lf 1540295949585891398) (lf 7674566188674247294990) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3383707)) (node (node (lf 1318945) (lf 138548129792120) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 936847139790258212) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401323032608) (lf 7231970438291049119770) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408175))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 53330676293661) (lf 6198817661073102192664) (lf 53330676293661) (lf 53330676293661)) (node (lf 95509714830349899516968988) (lf 1071955128611618852) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8634112179769926238370) (lf 8117450182627737239578) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980976582794) (lf 3441009) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920724719606218145800) (lf 810740299420041256) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953526449) (lf 936825693675814920) (lf 12953526449) (lf 12953526449)) (node (lf 69826572574823) (lf 8117459212916736180292) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 878294296783290396) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 108856349188104) (lf 1450033) (lf 1450033)) (node (lf 1679501) (lf 990900775847247880) (lf 1679501) (lf 1679501)) (lf 8523849851)) (node (node (lf 51129505521685) (lf 83572548173848) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515687) (lf 806241100255068180) (lf 1515687) (lf 1515687)) (node (lf 14430134423) (lf 8781388847497343172622) (lf 14430134423) (lf 14430134423)) (lf 3227913))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 864779649745649816) (lf 6862999526919656341528) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 882808893070671932) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547813) (lf 7674692299359418548256) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1342104577880981538) (lf 94566053838892) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 954875284410613892) (lf 738671705165299720) (lf 954875284410613892) (lf 954875284410613892)) (lf 202317723713616)) (node (node (lf 10671546503) (lf 1026927928967725100) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 806225706555179020) (lf 106114751783081) (lf 106114751783081)) (node (lf 1695887) (lf 5903651734897633214476) (lf 1695887) (lf 1695887)) (lf 2072827)) (node (node (lf 121506572230797) (lf 837756401773658142) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 1112477079225761818) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 8117504219226196017166) (lf 6241869851) (lf 6241869851)) (lf 3358995))) (node (node (node (lf 4764803079) (lf 3178833) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 7084324429206577840156) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 990899682174271556) (lf 8523341855) (lf 8523341855)) (node (lf 15504023721) (lf 7674728330355460833316) (lf 15504023721) (lf 15504023721))) (node (node (lf 936845489248256140) (lf 86871082819614) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103915728511141) (lf 135800692301860) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436383241) (lf 1071941381091704840) (lf 5436383241) (lf 5436383241)) (lf 2056371)) (node (node (lf 10805780629) (lf 1026927929907249210) (lf 10805780629) (lf 10805780629)) (node (lf 417811) (lf 666610813599121422) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 7231916387398939181068) (lf 14430134419) (lf 14430134419)) (lf 1720444884563640382)) (node (node (lf 8117414155484147122316) (lf 94567664451628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094124059) (lf 1071955127940530202) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441861204) (lf 7231970434992514236436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3277083))) (node (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 8412526040113556504708) (lf 9298023790048298139676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568160) (lf 1112510068198965328) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943843) (lf 8781532981377116962864) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161240211) (lf 9664815200) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 135800021008392) (lf 7449468967) (lf 7449468967)) (node (lf 1925327) (lf 846773490995822600) (lf 1925327) (lf 1925327)) (lf 16980549813)) (node (node (lf 8043618172539944263818) (lf 125357412614240) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 134702322458773) (lf 891811142040076302) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 8781587004781436207116) (lf 16443482325) (lf 16443482325)) (lf 3162371)) (node (node (lf 105014166282383) (lf 1035930178541109306) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 1071944679626792992) (lf 68723839311931) (lf 68723839311931)) (node (lf 17114521759) (lf 7231844337501482516506) (lf 17114521759) (lf 17114521759)) (lf 3408169)))) (node (node (node (node (lf 1161964990027153414) (lf 3359031) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 10625756967207516225564) (lf 711652310450946072) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472891) (lf 882803945067020336) (lf 139101174472891) (lf 139101174472891)) (node (lf 1603345245797105732) (lf 8117504225823265783834) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1215997190170861574) (lf 3359091) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 101716705222821) (lf 6641611587432091074604) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 693632409685573640) (lf 565315) (lf 565315)) (node (lf 110621361578709332567834702) (lf 8781641078763290329156) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446959) (lf 114354578415624) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465167) (lf 1071977664975962120) (lf 5436465167) (lf 5436465167)) (lf 16980599019)) (node (node (lf 33537050976269) (lf 774704907478728732) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466535) (lf 891794094777851924) (lf 1466535) (lf 1466535)) (node (lf 14430134423) (lf 7674638246268285353998) (lf 14430134423) (lf 14430134423)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 864774699392434200) (lf 1335331) (lf 1335331)) (node (lf 9298010295745849426076) (lf 936852081955274803) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369543845) (lf 8117450185926272122912) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417992845) (lf 3441021) (lf 88520417992845) (lf 88520417992845)) (node (lf 1342130966965370914) (lf 837768493180338228) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1630279) (lf 891794094777597960) (lf 1630279) (lf 1630279)) (lf 958515)) (node (node (lf 13745439023113) (lf 837768491234181172) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318390276241) (lf 806234502648332300) (lf 97318390276241) (lf 97318390276241)) (node (lf 1513271053890756686) (lf 7674539165976971395084) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980598973)) (node (node (lf 121506840682645) (lf 810740301567524904) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120705081) (lf 806241100657721370) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 7674539170375017906196) (lf 14832853203) (lf 14832853203)) (lf 3277077))) (node (node (node (lf 4764917767) (lf 3227987) (lf 4764917767) (lf 4764917767)) (node (lf 10773348927599370633253) (lf 6862972507520915324956) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 17114341567) (lf 936857579513495603) (lf 17114341567) (lf 17114341567)) (node (lf 15436906664) (lf 8117459195324550135844) (lf 15436906664) (lf 15436906664))) (node (node (lf 1204243) (lf 94567664803884) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 135804450734131) (lf 12685025453) (lf 12685025453)) (node (lf 876623) (lf 882793492458504200) (lf 876623) (lf 876623)) (lf 9224480056518695862450)) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 720654009127665678) (lf 1466515) (lf 1466515)) (node (lf 51132995624981) (lf 7231970430594467725324) (lf 51132995624981) (lf 51132995624981)) (lf 2089199)) (node (node (lf 18144022421519) (lf 837765197866680366) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 806241101060374560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 7305793440084505690132) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3440927))) (node (node (node (lf 17985404941) (lf 3514795) (lf 17985404941) (lf 17985404941)) (node (lf 6912598055) (lf 774706003769131038) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421873) (lf 1112519963803762768) (lf 106115691421873) (lf 106115691421873)) (node (lf 16980467885) (lf 8117504237917893689392) (lf 16980467885) (lf 16980467885))) (node (node (lf 46732801122323) (lf 13087408240) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524477583) (lf 135800423710728) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 990888681219162120) (lf 1925339) (lf 1925339)) (lf 1135041811574325428)) (node (node (lf 18143888236565) (lf 125357412778084) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002839869819446395028) (lf 1112503466699915278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 8781316789903305113614) (lf 16443416725) (lf 16443416725)) (lf 3293443)) (node (node (lf 10671579287) (lf 105562780860480) (lf 10671579287) (lf 10671579287)) (node (lf 33539064438813) (lf 846766893926080548) (lf 33539064438813) (lf 33539064438813)) (node (lf 139652608147614) (lf 8781370839695903424538) (lf 139652608147614) (lf 139652608147614)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 756688306724732952) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021021) (lf 1112497971423395888) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789605) (lf 7674584212968361459744) (lf 15369789605) (lf 15369789605))) (node (node (lf 9961593105864873598982) (lf 3375481) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 828759099802173604) (lf 7084360466799689891884) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630403) (lf 846754799297871880) (lf 1630403) (lf 1630403)) (node (lf 140203773485231) (lf 8781641085360360095824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 107212853674012) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 120952453488648) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448519) (lf 8781289767206029213708) (lf 14027448519) (lf 14027448519)) (lf 17114816731)) (node (node (lf 88521223397525) (lf 864776900026302492) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023615) (lf 936847138716516372) (lf 2023615) (lf 2023615)) (node (lf 14363033752) (lf 8781496933888400261134) (lf 14363033752) (lf 14363033752)) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 6420178592157042720796) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 990895278289027123) (lf 4362592303) (lf 4362592303)) (node (lf 13208400242012121219110) (lf 8781541979780278698016) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 114909770817679) (lf 3441023) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288702989) (lf 864793389479493690) (lf 3288702989) (lf 3288702989)) (node (lf 1035945575865442498) (lf 720660604922314760) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 679987)) (node (node (lf 31338296188937) (lf 107214464090164) (lf 31338296188937) (lf 31338296188937)) (node (lf 797232803100295312) (lf 1112496869495832588) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912791199888) (lf 7305631306099873546252) (lf 114912791199888) (lf 114912791199888)) (lf 2072765)) (node (node (lf 103914386137229) (lf 92368641196072) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 882803943590625306) (lf 12953526453) (lf 12953526453)) (node (lf 2056411) (lf 7674566191972782178324) (lf 2056411) (lf 2056411)) (lf 3408153))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 125906229469349) (lf 8412526031313100505116) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 990900781685899334) (lf 12819226783) (lf 12819226783)) (node (lf 7449960547) (lf 7231970450385677025328) (lf 7449960547) (lf 7449960547))) (node (node (lf 1812127763) (lf 107214061830190) (lf 1812127763) (lf 1812127763)) (node (lf 11611185293) (lf 78068748238856) (lf 11611185293) (lf 11611185293)) (node (lf 1486246157188972610) (lf 1071944679626637320) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8121131061)) (node (node (lf 10404369013426501156891) (lf 107215269593152) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 93091568025198314593337364) (lf 806234502782550030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 7305793435686459179020) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114718399)) (node (node (lf 10551816850933027094542) (lf 1026916382216585262) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1126004373065261234) (lf 891800691847618592) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135028616763703500) (lf 7674737328758622568468) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3211553))) (node (node (node (lf 86321394720901) (lf 3457381) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745419399) (lf 864777997927317534) (lf 11745419399) (lf 11745419399)) (node (lf 12953575585) (lf 666609712007053320) (lf 12953575585) (lf 12953575585)) (node (lf 138554170441932) (lf 8117450201319434911804) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 46732801187861) (lf 138551552508028) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384938639) (lf 96760446189576) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832771277) (lf 936852081955274760) (lf 14832771277) (lf 14832771277)) (lf 974935)) (node (node (lf 15944730714125) (lf 138551552344176) (lf 15944730714125) (lf 15944730714125)) (node (lf 466967) (lf 1071955127135223822) (lf 466967) (lf 466967)) (node (lf 134704470204565) (lf 7674539167076483022862) (lf 134704470204565) (lf 134704470204565)) (lf 3514795)) (node (node (lf 10671546511) (lf 9664659552) (lf 10671546511) (lf 10671546511)) (node (lf 35738221977629) (lf 891802890870874148) (lf 35738221977629) (lf 35738221977629)) (node (lf 193520556802128) (lf 7305703371390492999706) (lf 193520556802128) (lf 193520556802128)) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 9297933715856727310360) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557073053) (lf 990888681219186736) (lf 106115557073053) (lf 106115557073053)) (node (lf 2007269) (lf 7305703374689027883040) (lf 2007269) (lf 2007269))) (node (node (lf 113810124972175) (lf 3473785) (lf 113810124972175) (lf 113810124972175)) (node (lf 7181131821) (lf 837764095133827116) (lf 7181131821) (lf 7181131821)) (node (lf 6778691653) (lf 990869989521211400) (lf 6778691653) (lf 6778691653)) (lf 1144045712696787118)) (node (node (lf 10671562903) (lf 878300894926897196) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333661736) (lf 130849266098184) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1695943) (lf 7305577262904345001996) (lf 1695943) (lf 1695943)) (lf 2072701)) (node (node (lf 86322065875085) (lf 85771571626012) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361316282518) (lf 1071938082557026324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1736856) (lf 8781532962685419290638) (lf 1736856) (lf 1736856)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 9297915703657241051164) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341791) (lf 891820490371940420) (lf 4228341791) (lf 4228341791)) (node (lf 16040911015) (lf 7674638258362913259556) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559501) (lf 85771571781660) (lf 114910844559501) (lf 114910844559501)) (node (lf 33538393350181) (lf 1144019866924875840) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 882790193923571720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007251)) (node (node (lf 88520954929301) (lf 1135014320561684532) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 990890333708189708) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 7231862344203410636812) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980353213)) (node (node (lf 6936696433977169445004) (lf 810742500590780460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526425) (lf 936847139119169562) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 6936768486617095995412) (lf 1810525) (lf 1810525)) (lf 3522841))) (node (node (node (lf 22541666164743) (lf 3195229) (lf 22541666164743) (lf 22541666164743)) (node (lf 6641602578041397330052) (lf 837755299040804892) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260913) (lf 1071965570952183878) (lf 35738356260913) (lf 35738356260913)) (node (lf 1007723) (lf 8781496952580097933360) (lf 1007723) (lf 1007723))) (node (node (lf 10403094675) (lf 105562781081664) (lf 10403094675) (lf 10403094675)) (node (lf 3288719375) (lf 98416222961672) (lf 3288719375) (lf 3288719375)) (node (lf 1925325) (lf 891802890870751240) (lf 1925325) (lf 1925325)) (lf 7852564533)) (node (node (lf 120407194837147) (lf 116561319690324) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 846775145766289422) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 7674737324360576057356) (lf 121510330785989) (lf 121510330785989)) (lf 17047716032)) (node (node (lf 105014166282395) (lf 98965710962740) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 936847139521822752) (lf 1548349) (lf 1548349)) (node (lf 9298154428528259072156) (lf 8781587009179482718228) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3195173))) (node (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 6862963506918730334248) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557105825) (lf 792710503452475400) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135035764260307116) (lf 8781541995173441486908) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 10182981059645553180693) (lf 878300893584719896) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1071953480082833550) (lf 103366105989128) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679557) (lf 936856480001851400) (lf 1679557) (lf 1679557)) (lf 206716307161204)) (node (node (lf 51129237069837) (lf 774702708455473176) (lf 51129237069837) (lf 51129237069837)) (node (lf 516135) (lf 806232304161914900) (lf 516135) (lf 516135)) (node (lf 1540295949585891350) (lf 8781370833098833657870) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3424519)) (node (node (lf 35736342749209) (lf 6198808653873847435288) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570745373) (lf 1112503468176310308) (lf 68723570745373) (lf 68723570745373)) (node (lf 6913040483) (lf 7674692296060883664922) (lf 6913040483) (lf 6913040483)) (lf 3440943))))) (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 6346391613663047041048) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187765) (lf 846773490995847216) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 8781532969282489057306) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3457393) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318121824421) (lf 7084387486198430908456) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526433) (lf 990868890009567240) (lf 12953526433) (lf 12953526433)) (node (lf 62129856897071) (lf 8781541999571487998020) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6641530511650192507012) (lf 810733699330375708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 108863664209928) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 1071965570347876360) (lf 1695823) (lf 1695823)) (lf 8389615675)) (node (node (lf 33537319477261) (lf 1134990678645768216) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515671) (lf 846758097833058324) (lf 1515671) (lf 1515671)) (node (lf 1761479) (lf 6936768483318561112078) (lf 1761479) (lf 1761479)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 864779649745649808) (lf 837753100017549336) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9298023808194401697964) (lf 1112496872717058108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369543845) (lf 8117414157129253093408) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1342130966160048162) (lf 864786794020339758) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1026932878448541828) (lf 792714901499052040) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 202317723713584)) (node (node (lf 14429708439) (lf 1135014320024813612) (lf 14429708439) (lf 14429708439)) (node (lf 97318524493969) (lf 806229005090111500) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714383) (lf 6493947545257412608012) (lf 16040714383) (lf 16040714383)) (lf 16980599005)) (node (node (lf 121508719730843) (lf 86871083057182) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 738675004706947098) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 8781587005880947834894) (lf 6107586587) (lf 6107586587)) (lf 3178773))) (node (node (node (lf 1543626759) (lf 3211601) (lf 1543626759) (lf 1543626759)) (node (lf 10773132750418941878306) (lf 774704904257503260) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12953575611) (lf 1071964470836232243) (lf 12953575611) (lf 12953575611)) (node (lf 1884388) (lf 8117450188125295378468) (lf 1884388) (lf 1884388))) (node (node (lf 7674638256168252850316) (lf 107212988088350) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318390243469) (lf 98418102820912) (lf 97318390243469) (lf 97318390243469)) (node (lf 180325276237832) (lf 738678302235164680) (lf 180325276237832) (lf 180325276237832)) (lf 1859795)) (node (node (lf 12416393365) (lf 107214866874426) (lf 12416393365) (lf 12416393365)) (node (lf 1482931) (lf 806225706689396750) (lf 1482931) (lf 1482931)) (node (lf 8043744303020015894674) (lf 7305703363693911605260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816751)) (node (node (lf 8117414157133615890572) (lf 94567664582700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8254890043) (lf 738678303241830432) (lf 8254890043) (lf 8254890043)) (node (lf 12839366271999406669852) (lf 7305757411287486660628) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293467))) (node (node (node (lf 1171595) (lf 3375457) (lf 1171595) (lf 1171595)) (node (lf 8412526040113757855876) (lf 6420241643651337650206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806208975238779502624) (lf 1071971067906097203) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16846282987) (lf 7674737344151785357360) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 13087408224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243471) (lf 87964353036296) (lf 4228243471) (lf 4228243471)) (node (lf 1695883) (lf 882802288551657480) (lf 1695883) (lf 1695883)) (lf 16443547861)) (node (node (lf 8043618171440365453450) (lf 13087211616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6936804533563976614036) (lf 1112497969141694478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 7231790287708884205582) (lf 14832803989) (lf 14832803989)) (lf 3195139)) (node (node (lf 10805829775) (lf 1135009370343440442) (lf 10805829775) (lf 10805829775)) (node (lf 33539064504365) (lf 1071955128343183392) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652608213198) (lf 7305631313796454940698) (lf 139652608213198) (lf 139652608213198)) (lf 3424553)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516209176) (lf 8412426949922274918424) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021045) (lf 1112496871911751728) (lf 139100906021045) (lf 139100906021045)) (node (lf 1603345245797105700) (lf 8781587012478017601562) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1216014782356905990) (lf 3391859) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11879653541) (lf 6862972516317008347180) (lf 11879653541) (lf 11879653541)) (node (lf 581699) (lf 720654007852449800) (lf 581699) (lf 581699)) (node (lf 110620845065368920025317422) (lf 8117504250012521594950) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 114361222430728) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 7231763265011608305676) (lf 7449731143) (lf 7449731143)) (lf 16980599003)) (node (node (lf 51129237020685) (lf 783712106733486108) (lf 51129237020685) (lf 51129237020685)) (node (lf 1466519) (lf 891811142442729492) (lf 1466519) (lf 1466519)) (node (lf 118211661586583) (lf 7231970431693979353102) (lf 118211661586583) (lf 118211661586583)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 2617548835) (lf 83570400690200) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808193998979228) (lf 936852088599216188) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134705543946405) (lf 8781532972581023940640) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 97316511015053) (lf 3539325) (lf 97316511015053) (lf 97316511015053)) (node (lf 1417261) (lf 864790090944610356) (lf 1417261) (lf 1417261)) (node (lf 5839052807) (lf 936830091722391560) (lf 5839052807) (lf 5839052807)) (lf 1007667)) (node (node (lf 18143619751945) (lf 878304193998700596) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766673) (lf 806241099718197260) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027440332) (lf 8117261023746805940236) (lf 14027440332) (lf 14027440332)) (lf 2072821)) (node (node (lf 103914654638221) (lf 837761899331797032) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 846761396367941658) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 8117261028144852451348) (lf 16846135515) (lf 16846135515)) (lf 3293461))) (node (node (node (lf 79187223900077411688054791) (lf 3375445) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125906229436579) (lf 7084333436405832597532) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 936857586157355078) (lf 12819325103) (lf 12819325103)) (node (lf 1884328) (lf 8781541981979301953572) (lf 1884328) (lf 1884328))) (node (node (lf 1543675923) (lf 107213927612460) (lf 1543675923) (lf 1543675923)) (node (lf 11879686285) (lf 135805658841139) (lf 11879686285) (lf 11879686285)) (node (lf 745539) (lf 891800691847462920) (lf 745539) (lf 745539)) (lf 8389599349)) (node (node (lf 50031738707987) (lf 107215269396544) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 806232303759261710) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 7305757406889440149516) (lf 46734814781461) (lf 46734814781461)) (lf 17114718399)) (node (node (lf 34636696870927) (lf 864786795630952494) (lf 34636696870927) (lf 34636696870927)) (node (lf 105016045559963) (lf 846764694902824992) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733455517) (lf 7674728321559367811092) (lf 121510733455517) (lf 121510733455517)) (lf 3490079))) (node (node (node (lf 17985536013) (lf 3539297) (lf 17985536013) (lf 17985536013)) (node (lf 11745435815) (lf 774706005379743774) (lf 11745435815) (lf 11745435815)) (node (lf 12953575613) (lf 1071977664975962163) (lf 12953575613) (lf 12953575613)) (node (lf 16980418765) (lf 8781587024572645507120) (lf 16980418765) (lf 16980418765))) (node (node (lf 29139004497941) (lf 9664815224) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015240155279) (lf 90163376324616) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 1071953475719790600) (lf 1794187) (lf 1794187)) (lf 991351)) (node (node (lf 18143888236557) (lf 1144039662764933220) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857884217955877012) (lf 990869989521514510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 5903651735997144842254) (lf 134705007206597) (lf 134705007206597)) (lf 3318163)) (node (node (lf 105014032031887) (lf 105562780926016) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 846775147242684452) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652339712158) (lf 7231862351899992031258) (lf 139652339712158) (lf 139652339712158)) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 1597573) (lf 1597573)) (node (lf 106113677910161) (lf 6641602569237720039448) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557138605) (lf 936845484885434416) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789637) (lf 8117306070738196004896) (lf 15369789637) (lf 15369789637))) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 3959808045) (lf 810742497369554988) (lf 3959808045) (lf 3959808045)) (node (lf 1728707) (lf 882783596853706760) (lf 1728707) (lf 1728707)) (lf 140203773452463)) (node (node (lf 1677910023) (lf 1135014318951071772) (lf 1677910023) (lf 1677910023)) (node (lf 11215908654132681343016) (lf 120958292295688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1712335) (lf 5682263784414951669772) (lf 1712335) (lf 1712335)) (lf 17114816699)) (node (node (lf 88521223397517) (lf 963856091828633628) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 1112503467102568468) (lf 1368215) (lf 1368215)) (node (lf 14363033752) (lf 7305793436785970806798) (lf 14363033752) (lf 14363033752)) (lf 3326221))) (node (node (node (lf 13221666949) (lf 3539273) (lf 13221666949) (lf 13221666949)) (node (lf 1017911383462019235) (lf 6420223628153316507676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592287) (lf 990895284127760444) (lf 4362592287) (lf 4362592287)) (node (lf 16040911075) (lf 8117504229121800667168) (lf 16040911075) (lf 16040911075))) (node (node (lf 114910844559503) (lf 3506559) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094009381) (lf 9298023806540972556346) (lf 4094009381) (lf 4094009381)) (node (lf 963883583311200390) (lf 738675003700232200) (lf 963883583311200390) (lf 963883583311200390)) (lf 111830139851395718072385586)) (node (node (lf 10330428900450345598996) (lf 1026927929504596020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864788446912544912) (lf 891811141905858572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027440272) (lf 7674566187574735667212) (lf 14027440272) (lf 14027440272)) (lf 16980353213)) (node (node (lf 121506572181645) (lf 1026913083681701928) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622761) (lf 891797393312735258) (lf 12416622761) (lf 12416622761)) (node (lf 1794203) (lf 8117288049742616723476) (lf 1794203) (lf 1794203)) (lf 3424537))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (node (lf 99517413499013) (lf 810733702350274588) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 1112510067527876678) (lf 17114325167) (lf 17114325167)) (node (lf 8255299691) (lf 7305757426680649449520) (lf 8255299691) (lf 8255299691))) (node (node (lf 5570256915) (lf 107214464483380) (lf 5570256915) (lf 5570256915)) (node (lf 12684992653) (lf 98415820259336) (lf 12684992653) (lf 12684992653)) (node (lf 1695949) (lf 792723697592205320) (lf 1695949) (lf 1695949)) (lf 8389566565)) (node (node (lf 10404369013426366930962) (lf 1135014321366990912) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 93091568007182266614972436) (lf 792711603165724686) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804051) (lf 7674728317161321299980) (lf 14832804051) (lf 14832804051)) (lf 17114833089)) (node (node (lf 10551816850382935736334) (lf 95667176210478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150620029082) (lf 891811143248035872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 995415378645057692) (lf 8117459186528457113620) (lf 995415378645057692) (lf 995415378645057692)) (lf 3244321))) (node (node (node (lf 95117487743109) (lf 3506533) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503581351) (lf 86868935573534) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 693631310173929480) (lf 106115557171377) (lf 106115557171377)) (node (lf 138554170441900) (lf 8781532987974186729532) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10182836931263069331474) (lf 139647641542782) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 131404458745999) (lf 98418102239240) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712333) (lf 990895278289027080) (lf 1712333) (lf 1712333)) (lf 2089207)) (node (node (lf 33537051025429) (lf 138551552344184) (lf 33537051025429) (lf 33537051025429)) (node (lf 516147) (lf 1112519959374577678) (lf 516147) (lf 516147)) (node (lf 9003002017000365523092) (lf 7231844330904412749838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567)) (node (node (lf 12819095695) (lf 138548129792096) (lf 12819095695) (lf 12819095695)) (node (lf 68723839311925) (lf 891811143516471332) (lf 68723839311925) (lf 68723839311925)) (node (lf 193520556802080) (lf 7674638252865355120666) (lf 193520556802080) (lf 193520556802080)) (lf 3326251)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 106113677861009) (lf 7822203197156533583896) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472861) (lf 990890336124108848) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876165) (lf 7674638256163890004000) (lf 1876165) (lf 1876165))) (node (node (lf 96217938911367) (lf 3506553) (lf 96217938911367) (lf 96217938911367)) (node (lf 3959808035) (lf 9297996777246626889772) (lf 3959808035) (lf 3959808035)) (node (lf 1459221260487139394) (lf 1071934784021839880) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1144045712428351662)) (node (node (lf 10268893319) (lf 878304193461829676) (lf 10268893319) (lf 10268893319)) (node (lf 97318524526761) (lf 130853897093128) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714439) (lf 7674512144379207122956) (lf 16040714439) (lf 16040714439)) (lf 1711436586065756252)) (node (node (lf 103914386186389) (lf 1144000076923781148) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515577) (lf 1071955127537877012) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7674737325460087685134) (lf 1794139) (lf 1794139)) (lf 3260687))) (node (node (node (lf 1006706695) (lf 3260747) (lf 1006706695) (lf 1006706695)) (node (lf 29140078370853) (lf 6420241642551826022428) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 1112497972765573188) (lf 8523341883) (lf 8523341883)) (node (lf 15503777959) (lf 7231970443788607258660) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844690577) (lf 85771571191836) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941055082509) (lf 8053981280) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436399685) (lf 891797393312530440) (lf 5436399685) (lf 5436399685)) (lf 2007219)) (node (node (lf 10268893333) (lf 878307492936286266) (lf 10268893333) (lf 10268893333)) (node (lf 434227) (lf 1071933684510515212) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 7305649320498383061004) (lf 14430150867) (lf 14430150867)) (lf 2089087)) (node (node (lf 8117288054694580748428) (lf 837764098355052588) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416524441) (lf 1112503467505221658) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 7231916391796985692180) (lf 68725987057749) (lf 68725987057749)) (lf 3162395))) (node (node (node (lf 1677795335) (lf 3244381) (lf 1677795335) (lf 1677795335)) (node (lf 8412526040113757855906) (lf 837755300114546716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 1112519963132674118) (lf 35738221944865) (lf 35738221944865)) (node (lf 1958123) (lf 7305793455477668479024) (lf 1958123) (lf 1958123))) (node (node (lf 14161191059) (lf 107215269789760) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 135799618306056) (lf 7449485359) (lf 7449485359)) (node (lf 1679499) (lf 936838887815544840) (lf 1679499) (lf 1679499)) (lf 7852433461)) (node (node (lf 102814874558611) (lf 116561319755860) (lf 102814874558611) (lf 102814874558611)) (node (lf 134702591025301) (lf 882803942785318926) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330785941) (lf 8117459182130410602508) (lf 121510330785941) (lf 121510330785941)) (lf 17047716032)) (node (node (lf 10805829787) (lf 864793392700719162) (lf 10805829787) (lf 10805829787)) (node (lf 35738222026805) (lf 1112503467907874848) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616360984732) (lf 6051252716781923729434) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3227941))) (node (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339370061861) (lf 7084324435803647606824) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953559217) (lf 846753699786227720) (lf 12953559217) (lf 12953559217)) (node (lf 138553767592108) (lf 8117504244514963456060) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 99516339658901) (lf 954870333587488792) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176731410574) (lf 135802302988296) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13758931085) (lf 990899676335603720) (lf 13758931085) (lf 13758931085)) (lf 1693419988264583224)) (node (node (lf 51131384569883) (lf 810731505474502680) (lf 51131384569883) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 738671706172063764) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1540295949585793046) (lf 7231862345302922264590) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3490055)) (node (node (lf 53328528793625) (lf 6346382606463792283672) (lf 53328528793625) (lf 53328528793625)) (node (lf 95507501207548606221221916) (lf 990882084149420068) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7181475939) (lf 8117414153830718210074) (lf 7181475939) (lf 7181475939)) (lf 3178801))))) (node (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 10625612834976808796184) (lf 6641539518842936737816) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187757) (lf 846775148047990832) (lf 106115557187757) (lf 106115557187757)) (node (lf 55531981545509) (lf 7674737332057157451802) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 11342766245) (lf 864783495485456424) (lf 11342766245) (lf 11342766245)) (node (lf 12953460897) (lf 1071933684510195720) (lf 12953460897) (lf 12953460897)) (node (lf 69826572574767) (lf 8117504248913009967172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822122132367603810436) (lf 878300893853155356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 108859637678088) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 990906273405468680) (lf 5436465223) (lf 5436465223)) (lf 8523833403)) (node (node (lf 51129505521677) (lf 711654512695427100) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023609) (lf 846775146168942612) (lf 2023609) (lf 2023609)) (node (lf 1761431) (lf 7231916388498450808846) (lf 1761431) (lf 1761431)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 864779649745617040) (lf 9297996766251510611992) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9298023808194401697948) (lf 891816085010481203) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547845) (lf 7305793446681575456800) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842271574581174410) (lf 3391869) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1342130966965370924) (lf 95665565466670) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1026937276495052932) (lf 846758097832804360) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1657386792661942320)) (node (node (lf 7895918115861830975622) (lf 878300895061114926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783057) (lf 1112473779751305228) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 6936669403027247153164) (lf 1712209) (lf 1712209)) (lf 16980598973)) (node (node (lf 88521223348365) (lf 774711504548495400) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543145) (lf 806234503587856410) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 5903651739295679725588) (lf 8255135771) (lf 8255135771)) (lf 3195157))) (node (node (node (lf 2617368583) (lf 3293521) (lf 2617368583) (lf 2617368583)) (node (lf 10773348923201055662114) (lf 774704905331245084) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12953575599) (lf 1071964475467087940) (lf 12953575599) (lf 12953575599)) (node (lf 15436906664) (lf 8781532974780047196196) (lf 15436906664) (lf 15436906664))) (node (node (lf 936845490254913678) (lf 92368640958504) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 11879686309) (lf 135802302988339) (lf 11879686309) (lf 11879686309)) (node (lf 647235) (lf 792721498568917000) (lf 647235) (lf 647235)) (lf 1859763)) (node (node (lf 12416458905) (lf 107214866939962) (lf 12416458905) (lf 12416458905)) (node (lf 1532083) (lf 693632411363393550) (lf 1532083) (lf 1532083)) (node (lf 1744981) (lf 7674638245168773726220) (lf 1744981) (lf 1744981)) (lf 2089211)) (node (node (lf 1302559) (lf 94567664648236) (lf 1302559) (lf 1302559)) (node (lf 4228341787) (lf 806234503990509600) (lf 4228341787) (lf 4228341787)) (node (lf 12839492374438441861148) (lf 7674692292762348781588) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326235))) (node (node (node (lf 1269899) (lf 3440993) (lf 1269899) (lf 1269899)) (node (lf 3154452519) (lf 6641602572536254922782) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238511067168) (lf 1071971072536854608) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16980467941) (lf 8117459201921619902512) (lf 16980467941) (lf 16980467941))) (node (node (lf 1220629) (lf 125357412974692) (lf 1220629) (lf 1220629)) (node (lf 7449468943) (lf 98417028366344) (lf 7449468943) (lf 7449468943)) (node (lf 1794243) (lf 891809487940616200) (lf 1794243) (lf 1794243)) (lf 16443547829)) (node (node (lf 8043618172539877081226) (lf 138551552344160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857885867424759972) (lf 936826793187762190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 7305577264003856629774) (lf 16443416773) (lf 16443416773)) (lf 3227907)) (node (node (lf 12819112095) (lf 105562780729408) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504349) (lf 792723697793630244) (lf 33539064504349) (lf 33539064504349)) (node (lf 119861130412190) (lf 7674566195271317061658) (lf 119861130412190) (lf 119861130412190)) (lf 3457321)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 88521357631633) (lf 711652312061558808) (lf 88521357631633) (lf 88521357631633)) (node (lf 103916399599773) (lf 891809487940640816) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876195) (lf 7231862355198526914592) (lf 1876195) (lf 1876195))) (node (node (lf 1216014783430647814) (lf 3539315) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416524453) (lf 7084333445201925619756) (lf 12416524453) (lf 12416524453)) (node (lf 680003) (lf 738668406630367240) (lf 680003) (lf 680003)) (node (lf 110621361578709332567638062) (lf 8781587036667273412678) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957885309060) (lf 107212853477404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695672361) (lf 114357195898888) (lf 62125695672361) (lf 62125695672361)) (node (lf 5302181903) (lf 7305550241306580729868) (lf 5302181903) (lf 5302181903)) (lf 16980598971)) (node (node (lf 51131384569877) (lf 810733704497758236) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564839) (lf 1112497969544347668) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 7305757407988951777294) (lf 14430150809) (lf 14430150809)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 303139) (lf 83570937561112) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 936852084572684348) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7674737335355692335136) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059469) (lf 3359103) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288703013) (lf 9298023803242437673012) (lf 3288703013) (lf 3288703013)) (node (lf 6912794631) (lf 990873288056143880) (lf 6912794631) (lf 6912794631)) (lf 811091)) (node (node (lf 31338296188949) (lf 878307492533633076) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751733905) (lf 846775145632071692) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912791199888) (lf 8781343810401557757964) (lf 114912791199888) (lf 114912791199888)) (lf 16980549821)) (node (node (lf 121506840682637) (lf 864783497096069160) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639529) (lf 846775146571595802) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 6936696429023057936404) (lf 14832853147) (lf 14832853147)) (lf 3326229))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (node (lf 99517413531813) (lf 783712104586002460) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 936857582130823238) (lf 12819325087) (lf 12819325087)) (node (lf 1867944) (lf 8117504231320823922724) (lf 1867944) (lf 1867944))) (node (node (lf 1812111379) (lf 95667176431662) (lf 1812111379) (lf 1812111379)) (node (lf 103915460010125) (lf 98415686025224) (lf 103915460010125) (lf 103915460010125)) (node (lf 876611) (lf 936836688792256520) (lf 876611) (lf 876611)) (lf 8121131109)) (node (node (lf 10404224882845128286226) (lf 1026927930309902400) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 1112477078420455438) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 7674692288364302270476) (lf 64327672045637) (lf 64327672045637)) (lf 2089151)) (node (node (lf 86440483642843358226989070) (lf 963865987433283630) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 138001394393243) (lf 846775146974248992) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 8117450179329202356244) (lf 139103053717661) (lf 139103053717661)) (lf 3522847))) (node (node (node (lf 147337511141389) (lf 3391845) (lf 147337511141389) (lf 147337511141389)) (node (lf 15503532199) (lf 810734802398773278) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 1071977669606621276) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980418733) (lf 7305793462074738245692) (lf 16980418733) (lf 16980418733))) (node (node (lf 46731190542357) (lf 13087408248) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458762415) (lf 98417296834568) (lf 131404458762415) (lf 131404458762415)) (node (lf 8634058124478226382986) (lf 882808885621522440) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1040503)) (node (node (lf 33537319477275) (lf 1135033563021803622) (lf 33537319477275) (lf 33537319477275)) (node (lf 466995) (lf 990890333842407438) (lf 466995) (lf 466995)) (node (lf 121510330671253) (lf 7231817309306648477710) (lf 121510330671253) (lf 121510330671253)) (lf 3326211)) (node (node (lf 10671579279) (lf 1135012668878323776) (lf 10671579279) (lf 10671579279)) (node (lf 68723570860061) (lf 882803944261713956) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144034166482518174) (lf 7674584209669826576410) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3244331)))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 1138823) (lf 1138823)) (node (lf 88521223381137) (lf 7822194189957278826520) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557138589) (lf 936847140595564592) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789605) (lf 6936768493214165762080) (lf 15369789605) (lf 15369789605))) (node (node (lf 96216999387271) (lf 3424633) (lf 96216999387271) (lf 96216999387271)) (node (lf 7181033517) (lf 9297969755648862617644) (lf 7181033517) (lf 7181033517)) (node (lf 1859779) (lf 891790796242665480) (lf 1859779) (lf 1859779)) (lf 1144045712696983758)) (node (node (lf 5838675991) (lf 107212987826206) (lf 5838675991) (lf 5838675991)) (node (lf 11216124826914795126824) (lf 120954265763848) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040730831) (lf 5903624713299868942348) (lf 16040730831) (lf 16040730831)) (lf 16846250171)) (node (node (lf 103914654638235) (lf 85771571429404) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023591) (lf 990873288056397844) (lf 2023591) (lf 2023591)) (node (lf 14363033752) (lf 7674728318260832927758) (lf 14363033752) (lf 14363033752)) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 6862945485923151052828) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 1071960072789655603) (lf 8523358271) (lf 8523358271)) (node (lf 15504007367) (lf 8781587015776552484896) (lf 15504007367) (lf 15504007367))) (node (node (lf 97317584773261) (lf 83572548526104) (lf 97317584773261) (lf 97317584773261)) (node (lf 3020201997) (lf 102262635233338) (lf 3020201997) (lf 3020201997)) (node (lf 1035941177349128326) (lf 792718200033984520) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023669)) (node (node (lf 10330428896601853558792) (lf 107214464221236) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864788446912512144) (lf 936847138179645452) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14027423888) (lf 8117288045344570212364) (lf 14027423888) (lf 14027423888)) (lf 16980549853)) (node (node (lf 121508719730837) (lf 1134999474738790440) (lf 121508719730837) (lf 121508719730837)) (node (lf 12416622745) (lf 891811142845382682) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 7231862348601457147924) (lf 14698569883) (lf 14698569883)) (lf 3473689))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 125906229502117) (lf 810733702887145500) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1071965570347876403) (lf 17114325151) (lf 17114325151)) (node (lf 909419) (lf 7674692308155511570480) (lf 909419) (lf 909419))) (node (node (lf 82814444134824463330082835) (lf 102264246198330) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 846773498580074636) (lf 135799215603720) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679555) (lf 846766893925957640) (lf 1679555) (lf 1679555)) (lf 8389566549)) (node (node (lf 10404369013426501148690) (lf 116561319559252) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916265447589) (lf 806241099852414990) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 8117450174931155845132) (lf 14295916741) (lf 14295916741)) (lf 2081020)) (node (node (lf 88521357615255) (lf 837768496401563700) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126003273486450842) (lf 1112497970349654048) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616763703452) (lf 8781541973183208931348) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3277089))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 86869472444446) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 720652908340805640) (lf 106115557171361) (lf 106115557171361)) (node (lf 128658162942124) (lf 7674737350748855124028) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 10182981046451145187346) (lf 139651064135806) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 855780697969049742) (lf 135801497583624) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432077) (lf 1071960072789655560) (lf 14027432077) (lf 14027432077)) (lf 2023655)) (node (node (lf 51129237069845) (lf 702645114417414168) (lf 51129237069845) (lf 51129237069845)) (node (lf 417831) (lf 806229005626982420) (lf 417831) (lf 417831)) (node (lf 1761367) (lf 7305631307199385174030) (lf 1761367) (lf 1761367)) (lf 3358983)) (node (node (lf 7010483411371519295630) (lf 138548129792112) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 936838887815667748) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556703776) (lf 8117360110635189665818) (lf 193520556703776) (lf 193520556703776)) (lf 3359023)))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 7084274890716363292816) (lf 783709904489005080) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100905971869) (lf 1071953475719815216) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876133) (lf 7231970441589584003104) (lf 1876133) (lf 1876133))) (node (node (lf 113811198828687) (lf 3539321) (lf 113811198828687) (lf 113811198828687)) (node (lf 7181131823) (lf 864785692898099244) (lf 7181131823) (lf 7181131823)) (node (lf 125908377182341) (lf 693635708220506120) (lf 125908377182341) (lf 125908377182341)) (lf 9372022478413690945710)) (node (node (lf 14429659287) (lf 878307491996762156) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783085) (lf 135805658841096) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893165199) (lf 8117234002149041668108) (lf 13893165199) (lf 13893165199)) (lf 1711436586065756220)) (node (node (lf 121506572230805) (lf 774706006990356510) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543157) (lf 720660606197432346) (lf 4362543157) (lf 4362543157)) (node (lf 6241869907) (lf 8117459183229922230286) (lf 6241869907) (lf 6241869907)) (lf 3293455))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (node (lf 55528357437477) (lf 6641602571436743295004) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 936856486645727300) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 7674692301558441803812) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 792721505079378060) (lf 107212853870620) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 33538393350157) (lf 135800021213210) (lf 33538393350157) (lf 33538393350157)) (node (lf 4765294601) (lf 936833390257324040) (lf 4765294601) (lf 4765294601)) (lf 2023635)) (node (node (lf 10805780631) (lf 954870335869190202) (lf 10805780631) (lf 10805780631)) (node (lf 483379) (lf 1071955127001006092) (lf 483379) (lf 483379)) (node (lf 14698586323) (lf 7674584201973245181964) (lf 14698586323) (lf 14698586323)) (lf 14093884496544902529086)) (node (node (lf 8117414157133615939732) (lf 864785696119324716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 990876586591281178) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 7305703368091958116372) (lf 68725987057693) (lf 68725987057693)) (lf 3195163))) (node (node (node (lf 2751668233) (lf 3277149) (lf 2751668233) (lf 2751668233)) (node (lf 8412490009117514285188) (lf 864776896805077020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953509409) (lf 990906273405468723) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925347) (lf 7674728336952530599984) (lf 1925347) (lf 1925347))) (node (node (lf 10403111059) (lf 116557897359444) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 84665818103816) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695939) (lf 990882084149297160) (lf 1695939) (lf 1695939)) (lf 16980549861)) (node (node (lf 6862900449933387776138) (lf 1135023667417153620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996881045) (lf 1112496869630050318) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 8781541968785162420236) (lf 117112149942421) (lf 117112149942421)) (lf 2080960)) (node (node (lf 88521357582479) (lf 102264245846074) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 990879885126164512) (lf 35738222026797) (lf 35738222026797)) (node (lf 17114554583) (lf 6493974574551758274586) (lf 17114554583) (lf 17114554583)) (lf 3260709))) (node (node (node (lf 7526974222789667537028) (lf 3342703) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786647049) (lf 6862999535715749363752) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559201) (lf 882782497342062600) (lf 12953559201) (lf 12953559201)) (node (lf 1957999) (lf 8781587031169715273788) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 107212585041944) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 107764152565768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810637) (lf 1071964470836232200) (lf 1810637) (lf 1810637)) (lf 206716307161144)) (node (node (lf 18143888187405) (lf 837753103238774808) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515699) (lf 806234503185203220) (lf 1515699) (lf 1515699)) (node (lf 1761491) (lf 7305649321597894688782) (lf 1761491) (lf 1761491)) (lf 3178761)) (node (node (lf 53330676293663) (lf 6641530511643681980440) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899919622172) (lf 990890335318802468) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504023779) (lf 7305793443383040573466) (lf 15504023779) (lf 15504023779)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p33422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141544fa5805a066c06d810c9f470f0c65f4fa18036097a7cfc01b04b51f3643587cc9f3b16d43974f9b82de34aa7ccc5470bb53e5e38d8f828f4f228c3d34f9589e214b27c9c39109113e463c887d704193e3e07c8f8d91221ea27c5c0cf02a93e2644b88669f0f1ef445088269f0b09b417c43d3868e0f4a7c1c74b0ead3e062d485d89eff16bc2ec4f7d8cca198c3654f7b88ba082a7bcc26106b60e6a7bbc0cf01e93dd6279852e9ee71d4c2f54f7185b626e27b7c74b0d353db63a5875e9ed71c3c1e94f6989de3d9e24b86ca9ecb16bc45647eb877612221ffc3ff0fd6228440a4f6391be089a7b0c4c91e853d7e279852c9ebb151c2e4481790f6205a3cac81b0f293d6e2b085d49eb316a42808f57836a22b23ebc87b0fad3d563f588a10ff9216e451885a9e4f01940558f27001a028a7a9c5a90e5d3d462d485ea9e9f124427e80310c4a12927a5c0671e8f036c5404f3f81b616d40b04f278a02019405581af00fd3c3e37c86f50bdd37de37c86f50bc923d60b68849019e3cfa3e1c87b0f8523c62b281b70bad23b60f2872f8e9617aa393c7270e5e1b2a46fc473090a0e6a46dc34b069200aa46bc27f0489233e31c84b69003218c40048cb83ca179a460c01f0022140c04248b7806a13e42b784a2909305fc035484183be078c1cd45ed89fa02122f4c5ed09c217a2404c4e309d6179a3cbc34501fa0edc1b443d1868e0f423c1c22f1d4d1d6e3cb88a10efd1bfe302867289cb210426944dd8f2a206c42443d1889e0f42109c8910f0504962a385d28043084c26e88f1004207e43aa875a804322dc26e802103f22024033806509da13942f2812503ee113c21788f511ae23b4377870707561d0437f88af9e4e22ba45bc8db09bb07e4032806309ba0312404c02109da13942f5402189ba07e40318065018a0082109c4dd0425008601088da8eb713b403384e500ca17ac2f285871e1d137626e84e50a59084e0fc806700c6019406288e30eb637dc10988b703fa23047a58449091207dc20d8409072a232c46b82f7052a233a109c75b00ca018c0fc80c511c61c6c27684dd0426163c40485d311be16f47358e61098633aa109c4ed09ca084c22585e49bef019403181f9018a1c6c27684dd117617646fb475b80ca018c0fc80c50e36236c010875a9bef019c0318f471a4a061c6fb43cb867e0f2a7a6c0c511b53d2e03380651e930e141c081f69e8f05b40b88d489e8b22c445748c183f2018c03280c511813d0e06781509e83208c0364829914620a279fc1511e7b3ab43c548ad8aca1752411c795103620c208cceb10119008e4118825115900860fc806700460084007801709ca019479e85e308ae07dc08c88e3040a22da79ec8c103fe238a402c89910093cee0788352902722c44094f398dda1bfa401c17b1965041e00f800f0286041a1b3c6df07720d1420c825306cd1dc63b8880306a53cde30786ca9e2b3c541a94f35867a3c5e3698f169e6716142f34f318aaa1b2a78bc6ed074a3c5a797c14302093cb622a86989e57063c696480989ba008c007858f09451dd63ba880886a70cf41a94f29868a10641d986e306d13c9e45888929e3f0ebc3768f1e8fcf221c3f34f25868e1c541ec4f23903e225e44c88969e4315fc2f3436d868a0db2784c3471e113c7e14186fd1e3b1f9c443889a9e370d141d983689e330ebc376833d0da608f478bc6fd06a23c5678388949e27115c0fb4f118aca0432787c44903ed3c360bb8d229b5336a40bd8dc89e171dd441147b591321ed2784c44507a1222e0898f008ef31de444586b49e0f22a44014f05903e1f9644c87e490ef22c443b4885910e2212781c1871b4d3c061d6828302721f9c44387b6842713b4272806700ca008c0108017001e179c08c821303ed3bfe373836a9dfb12f458247b982f605b46da47738ee61ee277dccdd1df312f466c4ef7868e1bd438a86ca9deb0d141b3436b868a0daa11fc23f05010bf66418c7f097a320217dc2fb071e0bf2779c0f7105a1eae43d87aa950316bc0b04365868a0d9251cca3915020f9c5424ef1868e0f42405c43308ce0df4405881c9ddf069c7754eed81fe3bae031802d00fd3ba6241847107353b9e28285091b3a124c772c58509693b8e03182d30a0600bc040482b912220aa2bec6f30af93b86280802d036a01fa74ec0311d3912de24984b69dbf018c01884fd01013b7616280808233046c08c85e709da00aa76dc06501493b6615e806d1daf0c5c76ac78d11461ffa754c0631d513b4e45087ea9da31e443f9c87b10bd1db63b687f29d9f197427747e190c61f82766c5b10d953b2e39b86ca8fdb228c3f64ec985be023a763ceaf0fb13b160478eab9d561fb2761c5b509dd3a9e753806c9d83195c16e82a49d7f22a44464833914220ca405c8b110153af609682089d771fac450878a9d7301240474eb78a2e14c275ac08f1d67132c1524eb18f163abe45087969d5b22843de4eab91461e62754c4f701013a9e1238ea58f1e1f7644887dc8a6f146405245358a6a135429b486990d621a234ec5210d393a8e37b826f07353a86228871507a93a7e29280a88ba3104c2e881c49d3b13f42524e9b886a07fc2334e998dea1a5474bc2750c81090e1cf833d04860fc41a84e9585220a241cd4633873e0f7423045fb8bf618ca37dc6ed0df5) (ReplayFast.packedGroup 6 0x413e6a79053209d419e2d180cb02a9419629185eaa0a7414c6c880b119e6419473882ad185a30c425f8e7700a6229c28f8edb0422078c0ef82eb07360a2c19c50659a9e412c156803709f618ac2548c2d1862418e823905f8cc2197c82ac5570ace1b2a829cd4f20aa39c482982b720bd41862d18154a0bf33cc71f82b31cae12fc73b905d8c720a3430f8646a0b720c482cc79500d5415e30f8676a0ab353c829904b0cba13ec156862b0ced414e73f8d4f0a2205a41738cf3102201aa828c4fb0c4e19ec37084a8a09f0acc72b504d8ad2128a825c2b71c7d41262a380f6a08f13ec30e86769f0f3e1c82050458ede20c2809c72f0e96404a821c74b0bc94106067817702a140fe3e1879d01193d0e0b48195034e37ec7a18dc6a07b09dc19b503b911a0592049c09320733aac1524fdb806214047ed503784ee0c5a7c3cf87200140d611782a4a0671614818c639096540be01e848b02d206540d38dfb1b8e168c067880d09ca1e643e3876f1ff20a740474ec38a423b0a816c59d2057148427750298ec61f6412386050949409e2c284b2a04b121c7b650238f32023a810c5a310aa37ea80fd019054940762a384a2a0370bec4c650198fea139280bc4fd006201fa80ac03d1d913b962888ee4a02713ac34b46138466184a808c1931fed403e17382a48d3f1a7c2f4862f0aee12c2806c2ed07a5402e16c80a8a01308c401550078b46054a802c18d00e118b601a84a88c33186431686caa00716d439750018aa212727ffc62f0c890d6e019835a9ff73ab42d18ffb02a13ff675685a302aa3fee003877c9ff3168c7c5468b8e7a1a2a7fbc0db02c13fd631c874b0d393fce05882f11db53fc628e86390d313ee66798fb7807a02327d9c2f1014d3ec609d81410735184e30986350c053dce05882f10a4a029a7b5c03d1ea70b9c0474f4784761d8a773c03d011d3b960f28d909dbb008c39048ed8a3e014c05448cf8bd6114638a845107a522c616f8eb89153000404648a78a3e014c0514811807a1e2c757808e8a9b20442a686b49147023c00182a491433abc44cc2db1d71224601e888f85b6023a446c3471f61221e2888ee690e714847db48718a4a3eca437c5211edd1cbe290872e8f73149447647418a423dca37ec1730f711bce28d8ee48de3018c76e45fb8de217ea24ec48b093915e637985788af71bcc2bd46ed8dda1bf2377c6ef0e811d0e37787428e7f1bbc39f44b1891a12c21a8c33d06a10d5619e83548c6710c4319486b83263d1a431c3471ed521562918fb8909f147446748258a423d4a3e7c8250f9d1eee41287ba86fb22641be477b91321dea425c89910e1206e44c884e8edf206c3b747f590361fd23e3c81b0f8d1ebe40d87ae8f43206c3d0480d914620323b2c8a30ec91f6e45187da8ed321ac3b4483f90d6215241ec88710e520ee454888c907322a44534837915221ba06bc8b101ad0136458804c8fef22c43fb47c991621f2240cc863103114ee448853a8ecf22443b3477d91421df23b1c8a10ec51ad644786b48a77212c29d44d3907a134a407c83b09a5203641c84d28f4720fc269477d906e134a1bec80f06f91dde406837c81af1e8c06b404d8eee01323bdc77b00991da63be804c80171da400547658eca002a3b7c76f00151dae3b5800a8ecf1d9c00547638ec6002a7f7c19500fe13640b04eb98a1e3ae22f6c0630bd92a060338a8082c7019c0b1415f80ce057a0b2c06702c9059e03381668977124c25d44b3892612ca050c06501413a7e0328e9e8153019405443d9868e0f621ebc34707ad058603381608a8b12542a2408380c6020a042c0630109128e24884a281cb0d2c0724369868a0da274bc6f71d2d190637b864084871b6c12144b9892612e225ac4930969180e24b86028943124425044a9892212a2253c491094d129624884a4846b0d2411a40a780ca029a051c065014514de03285368103018c040407f80c601fa052c525014922de24888b69dc3018c7704e9d89223a727f6c5470ba93fae03280b100a6147c0f280a286b70e6c0a0835b02093fa62d78f5a9fcf14742774fd18b5a3f422c9c5850b253f9624988b69eb713e47ad4fe3838e16a4799c51b1e651ea644887a901ed3d1e0328f469fc3135427085d49fbf0bac1cd487d90c621f2465c52311953f7630886210d953f6e248856109513f6629185a911953f5e11c80f49fab18bc324478990361e227e9c49109f2158401b84a29d7f0df435a8ebf10190996147839a84bb0994009825c814b019402882f301493f462d586ca9f9f00140aa4fcd8382262a7cdcfcd030a3e6a7e6cd3502f2379a7e5c76d0f8920461be882510213f261e189de8f7f228c3df4fc7877212227e2c64f0c9a17fc3204fc3892213c42514fb980ca16d40f78fb89f833f046988d2702e235427e0cfc102da061c6fe4fc19c4a05ec6f04fbf8f021e36451878c9f7b12542774f3f892200dc2524ea180ce3cfa43dc3471d41217e42f887b10593eee2d485d49f73058400c80a29e8f07647a34fb7816623b47dac4d90a653b5676a83189f671d3417a869a9f633dac2ec4faf87763e4e7c981489f5b3eb40c2816f031234b27d6cfad032205f46914fad9a6e05e46f443d5868e0f523dec7bd01ee22843d24fab88ba0c62456c5a911593ea629e86ca911b223435a4fa782aa)) (q (ReplayFast.packedGroup 6 0x12942508e3f006a151c15e8dc7200a06343c887f30a46417c845859d20b93b2e032803f185a30c427f90c10926147c02984b7096a18dc2c08ecb1fa21cdc2b185dc9d9713fc27785d90cc23b2a866cfd10d96198427750a58566429403650b980ca1494810c65d0c3e42e27f5d0211fd639da810d0cd1cfa42646188c2d1ee639fc286848d09f6187483990211c7d43360589081218342ec73b508b892213ec277504b8cae2032816ccf31a9e3644860902d1cee412c72b90b72115412e8168e7719e643343cc878d00da043c82550cd9ed6432673f90338a3a40ca851c65d0a3a18e4835c4b70d3201541778e950c9940b673e90c91c7e41ac24884fb0c3a428c25284a1056e39fc00780350a8e01b432e8dc70f2206343f9902ca19333cc8399098a183432486050cb85b23fd23add04f0eb60182864c4ff007e30b461890a90b5217542ec85550ac61ca4863c6cb0c6e1912862c02504bd430e16d90b71d71430685f8e76a17713fc25f90bb1ce142fe85e906ba0d639c285ec4ff217718742b084a0821f187c146864e8213043c0088108a173184c7de50b78f3242d63c690b3856601b2858c147045142be0ee9010a15b16dc3654f7381623dcc17880a503c6077c4208e9509020cda7dec4ff0ce61cdc3948fd11f7a1b2a852d0a50f1542ae0ec9010a15313fc30d860f1fa217642ea87291e61408601f80b1056e40843c5900500e2371c0bd8dfb03b2036c808815f09c213ac0538673214f11344315021807e02c481090a58cae1df2851ccf320d30adc03690518f1641167578f6a914322843c550398922129425184ef0c2a189c29f85b30d9540562a880f69e871cb43654ee589fe30be398867291471e4c3c5876d1d5e228a2e6c22f00e23aec760454ba0d22262020c76320dd00fe2e6901501563b8c71f8cf3034e371c0d78e7d032a37ec2d180cf1dca05a46168c2b185e30c411790391cee147c02988a7041e071c16c8f430f8a1f0475687e10eda216415182a5078e0f2426786570cb21d9c73f803f008202947f988411cae0e7413f8777048e091441c86db1076152c38f85c8a0731734817ccf3213240a630e8e9ca02b17340d78e7d034e371c6c890291ce2154480a8e7719e600f40ca8dfb019e40bc73f865d0a3a40e431c86970d32115417b8273096d40e632e848b0a0602dc1668ee30cee38fc302822f208a1272814ccf30b9a06546fd81a71b8e033c2818ee50062428472b8f4f1c7e09fc01e82db045e40a426384cf2072023a80accf30b9a069c6e381951bf6033c80a8e7f0cba4264246803d0062428472b88990f321d94115822f1c7e0b4c315825f04c641441da8368a02b143c2468cf3007a17340d38dc7032a37ec0678503205e39c401890a11cae40543cc8765045608bc71f82d30c56097c13184a9076a1ba41b450a1816e426e1668edea05b40b482ed0750ce517362e6909120b9421e38d8672a1073b4c837c78b00e141762e6905d19e6353c77281691b2200f484b80711cfe1e4c3c5876d1d5e41bc72b82db210541be32e82c71c7e08bc8438ff08b9b33cc73b909920de39fc73b909b1b22173482e509f806e18ac25445cd80ca1974292849109f613bc2ce8d4f1dca05a403887910fe6427416b80370c5612a42a385cd0ce641d473e509d83ca3dca84dc65d1a9e3b940b480710f163abc75c906b05b239c427d861d0ce614846168c310d321a6c384863520aa1282837ccf31cee41bc84cc4bf1ce141be82e84fb21320b5c01b906ea13305a47728cf31a9e425c6c88e770a1a195c021848d20ba0b1c0588e3f045e01c43c9878b0a461db43b1877d05520a940a682d91bf6076405350979ed641a67588070841f3b6c10780a8a0bb33cc8348e7120ba42546c84f378c363cda84ac4bf212739dc848c0532119423e3988760a11b124c379505d99e6353c8348e7120ba395c25f8e771dca05a4038878b1d5e422e01e904f05b6422673f90838116071c2c2874b0bd141768358e77210641ac73b8ee502d233cc038878b1d5e1e4c3b68f6b1cfe197428e905d1c7e08bc31c8699210f0b64759ceb31dcd41768358e7719e63b940b480710f163abc7b5905d1cfd3dae2888f6aa10b13542718676a0d712fc679506989f6353c772816920e638fc117906b20d141fe01a904ca0d7353c83590731c7e08bc7728169208e197473f907f21073fac6c8508183ca229a83fc65705ce01c483ecebb054941ae8398e3f045e13ec772816920d641a672b80710f261db430e8ec120d141ae0b48ee51cee41ac6c88c2d1862411c27180b120fa0a4414488410146029c02782ed073541f60588339066611bc108848105d641ee051804f073541e62b484a8a0ef1f743c78070a0d713ec30e906aa0eb1c6c2e45073806e13ec837c62b094941ae038878b1d5e3ae417390689dcb3b94679504f8a224052772d06b1c7e413c0ca8dfb035e39f42d18503055a0abc72b80b71dbe0204738800d091612fc73b906f1b22147c4538ff3038e39fc7a186571dca41c63e184d2a0df413c0d78e7d034e371c156906b1c7e0abc72b80b71dbe39c42a8848b045e06546fd80cf0a0600f4817876f1cfe20c432e849d20db181433b506ba09e3b8c0558d910a060ab47a78e710c3e40bc834ce7f20a7197433b502f835e39f42888657205d413e827904b1a9d) (ReplayFast.packedGroup 6 0x353e16c8d4e87ab1c3c1ea4d918c0a3a72379cd9121221bcc738910319e54546286904a9fbf3f7c8a7c1f3014545360008060a28f16cc2d88fdc8de708e437990ed805a13f48264f578092143c04645898b1212d26c8cd910a0608e2446ca8102ca113c4464d9184721bcc016803f1b2237ec73fc19b226536466c891471ce233cc25f8e770b0a00fc71181c91eae39f42d1851b091612cc31c8e7f0a2243b47db4f5784721bcc2d48f56a297095c77a51498e961a5a8a3c2390de600b4826514585be02428a1c2db054545060b2902f02c144fe39885d2a27b00141524ec98a223b2289dc501034601fa898ceaf2245449e1d286eca2470b9c75c50d9872a0be20f6c1ed150138fe006908c986308bc3b24c2d8e2e4442379c6f3212244c473b46f399e6449c73886f3001a005425f90d88de708e428191311cee146c8138639226239dc249803f1c4633cc6c8803d1b8e38fc73e91271ce21bcc02a85850a36409c31e8e7f0a22448c6fd85b50a2230b461885e7038e07c47db839b0b321e641de882920024326302864e9c7f44c473b8e3f219144de22781649c7f44c473b8cf31b2200f401f82390a2244dc6fd81a300fe021406382ad058a38fc89cc2e71d8a403a89bc03f1c46371c09680cf03923edc3cc87a701ee151c89ac5850b2144ce03f8085059a031a898ccf3224e4262897c8390e3d44b61668080a2570b9c049500d89fa124403180ad201944a63d784e4a01b07bc2da80a3014e13bc00c82ed201a059a7d9c0ad1f65449e8148238a24b3aac75c5123819e4222890c68d10fa1e7a88fc03d1ec144760e48fb681d703ac124511b806213f488cc5610945445e2ce877ca22b1e344244f698b5213fc2ea85d90ac61554394c72921aa3da27efc0a31fbe3b6a889c3b706d1444622683d2929f126c4a7510f89fe1cc42ec42f385e60bd41cd510d8aba4352884c1f303ea0e6a7efc4531fbd441e2ce910583de059a86dc2d91db542ee0cf80db02c907b60f6909589de0594806c71707a5395e2d485d28b17162c2a24d4f838e02a211cccf3047236446a790951ce1353e86d8cf3217608e46c88491220e12340219109220a353c01f8e23030e01ac3c78f8d04261e2c2dd82391b2230b461880e7025a0714030827f1fae395c06581ef02c2057c26c871922161384006900d0151442e25184a50c224152884cd4f007e388c0c3806b0f1e3e34109878b1bf64414021848d025a033c7eb8060a20f417473b51058872371a86dd0db1c7d0936126802aa1b733cc11c8d9120e639c486d8053220712fc73b50dba0e639c467984bf21b542ee67990bb1cee124c11c905d1b21440613b864ea17742ec73e4fd79fae1d8a87ec6410c8d42fe32b82a49f731494051499d809e01441cd45058a46028a1e4d0d509dd08e601f8e231a9e141473e818700d61e2c75783c9047239dc249851b0b0a1bcc2598019133a071c87e8fb8933b161428d85b502ce265622885ee847333cc11c8dc7097e39c421cc03509f641321e4c03f1c46353c679803d0a0a39f40c3806b0f163abc7568087018237ec0e085a3039243dc0a988bf130e05447dc808b1cee034c28884390b0a39fc4ca857d107e22d4379805503ee1d4c1e4873f133942262d181c9207e05427b2c01b04c13c5e0a2813d073508e601f8087018233cc7118d4f0a0a39f487b8dfb0092061c035878b1d5e16d4287808d038e1e3c7c68213091a30ac073812d038a01840b080cb0ec603d411c8f1713353afe75580908a0b00fc27f850502d2353c711817f1b8e05b47b28dfa8a0b353c035878b1d5e42fc73b84932112371c75f910109fe124c2d4808d0a0a005c379508980d61e2c7568eaf1cee124c88090889fcf124c7f3508989fe124c01f8e230b523d846fd851b0b0a019c2f38505038e023275fc03f1c46072475f9088a20300ec37950ff80ae0e6a87ec5110c7239fa7b0c1c91ec2023287dc0cf01ed43e62bf8544a1ef012428790f5839205b4758c08d1d6201aa879c4ff0e6e15c42ed50f18cba3b0e0338ec2a11300fc71181c703923d2c6fd45058a0a1444277865d1cfd40be22788629d9704b44bb4ebf833e37ea01fc03f1d9643948178e7721123644055851f00a63afa844d02f1cee124c84490ef801a1bca876d04b0f3142268768e71091600fc76590e51cae140c679803d21ce38fc13f8085055a0b6c11790890f321e6c3ed8765042609140658061069a04a487581051b8d422601f8ecb19e6439472b803d205e39dc8279088a1db00fc76590e71c7e439472b8cf304fe00c474e85ed0c0a0ab411782470fb23abc76990eca05f40bc76550ed807e3b2c8728e5719e600f48738e3f055a3ad616d822f1d693afe4538edb096e078c31c863d05f10f1e1e383c91d7d43ae11782af048a03a43b350e98c721922873c50305a600bc0424fe78cba3f9a872c503016e438e16680829047208c80050e18f561e4286fc63d0971437615e806ca1b739dc24990d891430af44504f479e8e03e286cc6f31ced3fce2928ff2a1af1e643c6806ca1ab1984869c65f0d9543463748ef4a19f1b9c1b650c183ba0582849c7310cf12286450806c8b871c6c2e1502d856e403e32b822f201d3b2e6a78cf3205a3b2c849505d80a61bca7f5c79509c93b2e7658e7d1fd6395c84c8065185a30c427d861d20e6))) (q (q (ReplayFast.packedGroup 6 0x3a967528248a43f456c0364f058b463c1490f4eb38e6a17621b5c3b50dce094c1b5437d8e0e1bba023c045008e0df21abc78b1d5e1e4c3b68eb2822b04541ab528782f20f0c942c07108024a0e40b8790899308bc122435782260d5c264808ca50341440354f1b8dd2040c78d527f8e6619e293ec73b0cf1152e159854a91c72394471802a9f270eec10c8f929fdf07640ca8fef00fe006426a80a2a4f71d3c0f385eaa4f3168c1e1922d1f96464a93bc18700dd49d618b83a706313eae15d8faaa4e706e4929527183460212937c2bf032201ba936c22f1d8149ae13f82bd063549a624690a58a1a4292933c3530dba1b642e4435781a6044c0a8425b86ae0a3c12d51af816646ba932c12d04fe018292ed04f05be497281bc2ad206d498e2c292618286166292fc88f24bb33cc18b5253805e494a92dc735037214047c052598b0a166292bc4f701723bba92ac5f10a5545562d183c3245a00148aa5253859e0212928c11f0bc93af60c18ebca49f1d3c926c05105f1464e32b9192a4970e541494f278a4607947935249876e0d923b8c7770db61dc2923c2350055409e28d9026a48b16148fa524380220592920c3c3055148fe17880ad231548f61e186571ff907ee0a781fb07f9072e02281cb0119466617891989f4300347d0487f8d1a1fd443f523b856e40b475d900483c7078c74a52398b4607240a95237856e01b276bc2df1dae01ba91ac78d233d48ce2668007099e48b41e192318f8a48be3b682a8a45b0f0c0be8154a457072410587d30fa21efc7578091011613240008150a4530ed41b2522783123dea912c35f04b5488e029884ea443067473e521f82f6054290ec6290c2e1b2a8bac4d922e90d6e019835f04c200941a4823106b5486e27a85309e7f13c479f48b391661bba90cc61f0a060b4c82952178a060b5404152158b4605c40a85213830a01c28aacead1da6054c15181c722a948462b091dea41f028c113804f00a2237a906c61f0ce941662e3905910c1482e05e8534a10302ac840520985b20aaa903ce950736481623a8330a4071ccc33a52018bba01ba8ffc5a9227f13fc89f51fd8616082a86fc05721bd43fe02a90fea3f713f425151f9877a05228fbc34f057628fa8fac5a90a3617928f9c2b900d912a601884a8a3e3050c084518d85023c74376435586aa3c1c44a918ca3df05b403551ed80a6147c25a50318a3a40c28f5c34f131d3d960068f64a3d307240a751e7804a09828f2c1c91f6e13240a851e3831601aa8f0c2c100e1477e27c84a0a3bb146405151db8da21bb2550c501037202124e1c5291385290e55091db147e0f7452151db95420f841f38a92a3b30b1c8c24f11868a0d2c78851d7819e3c140aa51d58c721a6417b91cf80a612da550ca4115220fcc54c4a9d868e0d148e74a97a3aa2a8454b83dd153947568ea8a9907d22a4a8eac3e307ea2a428e9c1ab0ade00d408651d18a16023a8e7c1b108fe1cd421351cd8c1e3f42782c7c30f2201c23bac433060e099c78246b58eea1ad28e5c50b0121472627584d90ce5449e3699126a38f142c6c451c589d613848e1c6f70dea1a5a8e0c033020946fe06c810480b3139c276838d00b2236a8dec011001a049a8ddc78b00d946e628b852c823300f408c51b7838e179a8dac1a908fe088a8d9c8a902a1177676885c48baf175c26c85dca363114c17c51af8a3214ba8d6c1b90592020a8d5c01100fd46a623d8334a34f16d40ee85e6a083168c82051a590be17228d1c7c710c10d661ac8104a3431e4c036519f831a01aa8cec17b00d5447e096816b019e03dc3d28eaf1d5a447a8cdc00d003216bc0d18165150202142ec844f0822218a782c3a71e0946662928eda8cfb1b3c37d46758cea136c33e4f1f80be3c7a8cbc5b502c509c601588db04e20e6a782c2831e0a119a386c11303fa04e2385c70b0e1a13ba8cac00d0036098a8c9c2dd054d464624884f909dd463e28081af0ba9463636986eca317014c28f8edaa3131c0c39f5187886a118a3cbc41f0f2d461632e8678a30713d42965181816e020a815c5a9205545fe2928698915b05a4456517d8ca21f9e38d86788de300bc37843a1874209041a882810fce201a89bd1371fed1f8e3f1860ca2f702c40f28226a2f306ac45651778b5241328bac4eb0ced45ce0cc85af0ba920de243908e8fc720dc3f15171809e3ba28b7c6ed1e4611828b6c02d036a02128b5c5550ac643528b3c031059a18748b35169830e01aa8b3c0850952173c33e51658b5e05928b1c147027e0e6a8b0c1af21c9410e2909042a2bf05ec2d185c4a1a719f433b870b21a543062da90c0a2bb0a34163833880830adc1178040a2b71d9c3c751598a46079405151578e6217642758672a2ab0b640535153890e0774112514b890e08a2899c6610cbe15b42ad86caa1df121c19c5099816e3bba832c1c901191e0e15b8782a0bb08bc123504d8a46179a7f4c5a3101939de0f2906499e73abc3fe403f807e33ca738ceaf1ead371e2da8164847316740b2403f8472140c6e38e71097e39dc249905d007d1bce32e869a807f3fa473b849321de1bcc0b48239007e44ca7f4cdc7213139f60f78ea09c47138404d8ff69bf71b9c8a54dc7847200c46fd904d1b8d37ee3798169007e388c0b581831bf63fa473e4eeb8a063baa881d07102a9) (ReplayFast.packedGroup 6 0x145c581804909160d0c1a087670f361d8c3c582970172144426684f322d23b240468ad902d22b9457981c7028602f4110451789ea144e289852c882345d42088672852f0a5c1acc517230505160a28358901f0afc96942979856130c48284cd101e2b6414b8ade901f30ac245880f09e6061c2618ae4901f00ec024803d211a2c0a14bcc2b09160d0c1a0880f0ec60a5c8dd480f8076012401e884f16050a5e285848b06860d043b3879b011e02340e390110b3a0a5c4074c2b920a13345c88bb901b631140c8818718564b345ec4c45891613cc01d8049109e312a482c17b233a3cf44824b3d95ca42bc56f490586860cfc83044f386860d048ad806a88df3cb434b435b83b611bc11240b9920a311424580b9167a0d0c1a0835b00d63f0c3c5435b81722cf44828c4509160d6c6328343068205a496c87630f1613cc5e08ea103ba2f8c8b4818518da402461b4ea1a03a2e6c2798bc102d23a82279c0b9167a2414622848b06860d041ad8c6525b21d8c3c58169233a05e46368c3709e61cec7c0501d82d202e459e835b18ca06340c5817318da30dc5e0900989e6315e2d78eb2920b2c6c05c8b3d06860cf44828c6d18ae2e6c8cf818d0f1e3e347fec0f501f204a42a3859a98af0d6c6328c1f89e241fa482c905116e2e6a482c0b9167a307c5f185a91209307e0bf92dd0f561e44424490581722cf47ad8169036230dc2b08fd323be300430284cf858241dc754435b81722cf4267835b18da24146228fd31ff90d6e1ad8c45120b130c58d44cd86860cf48cf85510999186601992248bdb208c8cf435b81722cf41a1833d0bda30041ad8b9b233e06343c78f8d01f2151c95445ed899e02e415b8b3c86b7133c05c8b3d06b60ae461b435b8a16315c3cc80b9167a17b460f8b1b007a02340e3834306b605a40d4819d25be2f8a1adc35f06860d0419e835b00d624148ad435b86be2b3419d817b030e2f045f180db1fee4a8c96791c10e3216dc09d8fb10c320a141ad4c57899e02e459e8acd06860cec1a0878d233e2e6c01a8b1b007a01ac8b4876502d205ec0c88be3091a2f0461b8c5700ce036c96782b718020d7c8048fb123813ff615b8c00899f02e459e833f0682133c3288f8fa3420aa2267d2d7099e1e2c7c78343068213ec622848b1f874b643b14f8f8f261f8433b86051d52415c6004ea986820cf412447c58c0a0d0419e82490c3e30022f6c0b9167a17b43c9876d0eff0acc8a145ed81722cf415984cf817201b459e44cd831a131e7c7878e860b05545e040b9a5ae02e45cd802d254a02e45cd84cd183e0cfc19e8169034e06cc0cd81b517c630dc5e08c6d08ba48e43e2881905620ff205cc0b918ca142c1a1833f060a05a496c84c718da068c0d78bc117c6072481f814e898f4b6418281690172319428584cd25ae021c1a1833f067a131c62284fd1dbe00c458d80c725aa06542678bc11ffa1e9480e80f8898f0d0c1a0848b23f6002e3d5800a860b4b6405c8c6525ae17b4622848b0a16133460f834306821d9c3cd888e8173133460f92d706860d0427b8b1b007a0c142f68083010a311405c802f09162f8c6008763025a09fc3bf8060860b4b5c58d803d099a307c1a1833f067a05a496a848b098e31140188edf1f8602e42a38be301f2447c09687ad0f4a1eac5e088191d5e1e140d0808f00c230dc183830507f9133696b84cd18ca02ec27b8b1b1d523b7c041803d005a31145cd848b25a9133696c84cd163547ee1a1833d0aa203e2266c50b25ae4b845cd92e302d24b5424584cd188a00c476f80b717c64b743d28f8d1d5e217488e8bc1034647ec636854725cb17c42e252d586860d043b187670f4a1f0496a52e3a5ae4b8c2f6c0310bd94b8628592d7005a4b842f692e389863112970c34302d2069c0da819b17c631b496fd08917814b5619f816925ba2f8c0d7819525a94b761a1833d025a03d296bd2d7183e2c6c01e92dd059a2cf296ec2ad06860cfc1a0806d0f261e2c3b68763099e0aa27a5c19f1e9546863b691a091af0d0419e88d6a5b70d0419e8244a5a70cfc19e818525a54b5e96b92d9807a2c6a96bc2ad22861db43cf87ef06860d0444784c70ecd4b565e08ff918d94b4e22e83fca2870cfc1a09142a5a316bc0d285daa59f065c1e681db02bd4b360ee85b5032e0582965c2d501014b264308795233d4b1e32e8698a58b0b7c76c52c3a4aa137493b52c18a3613ba95fc16109c2028a95ec7dd0fdd229601d908c8ef31de445287209ecf12547b341ed802200540f652bb85a619ea95cc0ad23314ade0cd8e7ca56b04b487dc16b21f53cfe3128f3ea56718142505079806a41e2857c5b5215d4ac627d92af8c3a1292956c4fb0c3a1282955c12d13f54aa627d909ea23313e488c52a782c6059c06d81c49d6b1dfc75787810fda3ad2853c411214d4a962818084a2070f0c32b9102a547036c0af50098926015c80452a1816e3b8a94fc5870bcd3f0638287209f5b1b6c1a945fb9f5a3f02080c6e90202444a135c26b0d0a17ea94ec3af0dd94a6e1d78f3886fb10f41be5299910a1a928b7c6d322dd4a5e02f8282a52b1b3437652938db20d42948c6d906a5008e011871ea51f0ecc946c6e31de922267858888a517142c08cc11900d548ae0b8922a9f9f3b4c75682a7054613447e74ebf8a223afc807528980da)) (q (ReplayFast.packedGroup 6 0x241456548278c3e457414686750832097204fc09b067e0d0404f84ff0e7622b433a84e30ca213ac3028f99104e00ec904409f8676026c091848b013e4b3c279803b0142028c16c84e30a3249ca04fc09b013e115e23e8334813f026c04f921b013a027c17681c70676026c399847d0cea0ce432184b70eb22ed437a81e91d29048e17885250cba470c8cc869b0666029c09184571d29026e1a18341091602c404d8aed179a2b9415c806d0f261e2c3b687631f8641dc5e94aed813602c405a8aed0c3e19d438d92870e620cfc19e8c65259601ac3c9876d10323cb491c8c36a50f187c33a828d05e2149432e92338d361d541984aed81362bb4808d0570572061403692330f2640446005057867e0d0461b8beb0cae0adc7c74f2d898641dc57c4aed813602c424582f115da3a7c00c803b09e605a479692cb030a2a045d64aed8cba415c31d86390a4a0bc434d91c3016a2bb4849c4ff21252bb622b81c706762ed40f48e95250d026e576809b0c3e0a3433a825d08320cc204dc0b106860cfc1a0848b01362b945e282b700da1e4c3c5876d0ec6456c1548bd380862f8c3288bd325b318e482b409b95da026c96c84ff0e7622b433a84e309d61814054803b104d4b6624592cf09e600ec05484d509c649fa967c33b259e4a240c385b922ea16dc5658f368137071c04d92d589fe1cec456867509d618142ec8343067e05a40d2806b0f261e2c3f08ead029e4b545d2409b812a026c576873308fa19d419882890c861d6425b86f5016a0cec0e38457176a07a49034bb586860cfc944806b0f163ab40a78bb9097a2ed2576c0b1016a0b64178809915da4b5e30f920295db0cfc1a092d315da49cc32884eb0e6619d430292d925ae4b3a96cc33f068201ac3c9876d05554b5e7cc82aaa5a70cfc1a08bc517c6195c15b91a1055549ce93f8aed89b213fc93992cf00d61e4c3f0876d25a61ccc33a860509862bb496ac2b71d514b3e9679288a5a72fdc15b915aa59f05a40c3817f1fee2e5a939c33f0682300463682b724e645a2965c185030e30ca947cb9f120a2f7a944c18702da2efa943cee9066149f627f873b24f306c47c0508382e6053a632c03f18ca317c5ec82b920ee061c8414797867e0cf426a84e30cf214ec431879715220ae42438bcca4e73aec1515209a4123b6a91ec61f17f948e615c8400a46701ac3c98819067e0cf41608b7d0802181438d8674a45b0d7c12e44dda2d2137492a522585724a1a90fc17d24793d860b58f60a11305c48444eb5855e3ad275fc2e71d7d47ee15892789e0b05ec782519b8a02466a8ebc17323ad455e27f91568b9b0acc2e650138a42404a806c5232019221e2868886a3e7168c916517f82e248e2004c00924651b3e36786ec80b30e2c02c51678a06459a82bc2f122fd14ee163905681af0d0c06b448f891e14ea8ecc50325953fbe0558feea37714548c151ad8a0246b287cc5b121f13ece2928fb2a00707748014ff982ee3fe28b6c52303ea11540544f1b8a0245b25b8c50124e5105e20b8f1a8f2f106494744a989fa12a2331c6e30f2d184e33186128eff02e45b8429789c619e2110c4f509fe317a044c08909160d0c1a08221055a0b2c03682970f1600f43b142978efe2bca110c089052e181430f822109fe1cec33c84eb104e00f479e8aec8443088479e8bfc852f0224110848b06860d0433a873b162600f43b387ef052e13d42618c5e9f331fbc3b6882b0f26127403581691f31456e19f83412287195c154501d8e7619d279ec341067a3cf2413c48b06860d043b184f3104e05a47cc849c9e7b0adc9444bf38596480a456c4ff24f902263bf8bf322863cf48ad84ff115a02245d480670b5e0ae47f3901ca2b71dfc607514397e622b4110848b06860d0460d82bf00da1e2c3b1803d162541de32b8fc2a0133aec1544c278f26195c9174bf3915a0224110848b06860d0479e9009055a0b1c0368bf3184e1e4c3c5876d0ec600f45898adf09fe019c2d7902d1fce02e2804c8ad20ee13fc8048c270c3e0ae48d08296984f122c1a18341184e2bb25f9c48b06860d045818bf3007a0b0490f50778442122c1a183411626309e01e8c26a0c3187c327501d80da02e43c990118cae1db47e1500985822df403686050f261db414b4b7d85822df40364fc3867e0d0415c82a89e7b22b4245834306820124613c7630f1647ca56cd1a1205922b61108c3301122eb42d7806709fe122c1a1833f068222b46138fe70172195c17382ab0fde1d9c01e8af8915b12fc57c4297867e0d0433b90530ca20a5c05c4089844202240bc8c3309fe05cc4568ad89d4302f490d408989160d0c19f834109e601ac3c9878b0eda3ab40a7815501123a82796c16d02f22f32750c4d10555315e27f8c56967b16bc0cc85d8898f0d0c19e84c700d51dfe3bf8ebb21652b6659e8ad8988b1cec9684c2ba1ba0af45bec7930fc23aa259ec48b06860d0401e87630f1601b459e82b716f92cf659e8b8109160d0c1a0803d0ec61e2c03687670f3608845cb84ff1ed602e48ec873b05722e1259ec48b06860d0401e87670fde1dfa14bc2e7055508861108297099a2e442618ad8852f122c14b8b0b167a12f40c38b03114a13ca14bc2970172122c1a1834118552cf64828b3c84430a5c05c848b06860d041108c2b807a1d9c3cd8f6a8443) (q (ReplayFast.packedGroup 6 0x134156806d0f161d8c01d8ead0f261db419f82c701623fcc82b823f15923f0c83b84d1060908fe2458341068601b43c5876300761e4c3b6833f03b208fc05041cf89160d041a1804d055a01b43c5876300761e4c3b6833f05962ed45c081d921560a8c270900a81370134156808906f20d0c1bb8375067e0d04245806d0f261e2c3b6876310822ed4165809b039e241483b82a317720ba425e84c30ef61fea420c0691082305425e8c0f01922bce0f788a690830134156806d09160d041a1878b0ec600ec190c52303de028c19080a8839f00fc2618af8813720643b682ad0d5a0ddc1ba86ab067e0d0419e8c3317be0614200907705460ba438e88390ff10136044804d10822d6404d8acb039e424c5b64841809a21020e7c905099a2d1c8578b42813702240268b4b01362d544f08b59039e2bcc5b641cf8112013404d8b55169627845ac833d120a13340c38b471686067415981cf147e0d7c5a88c2b0c0a19d2579c4ff013602240268b5506860cfc39d8af3168e05b4035878b1d5a2e6a579d2d10a8e15945c28b42959b00640514ac9959224140c88bac959330cc0bc8bbe94cf2ff44828ba4809b0134502c4f5109b146429647c58ca22e5a2e0c19125962f32092c1250939088639d84f5034a3dfa0eac0db033a00cc1af810c839f0cfc19e8a3f081a2902026c09b159a18145d4822103aa07e4566860501360224359837906de0d0c1bb83750d560d0419e848b201230ac26184bd0f8a0afc036878b0f1e1d8c7c6882b0ef6013424e87cb0f62213409c81cf17d62e2c2dd817901ea154a0e7c1f9029607640e78a67140a1b9c0a1911284430754566860501360cec5798c15159230ac5fb86290c2e3cf41108c5f0e7606c47e885c10bb53cf6564833b120a13345dc8b9121562c6e2dc90ac95e72bcc26184bd172e195c58d922316052fae5c5890524792f1627585d895e7026c57941d5959a0754302809b201230ac3e282bf00da1e4c40c8bc48f8b187c5f541d583aa2b34302809b0f8a2ea660a8c2b0c3e2fda3e2c73b09fe16ec302809b01121acc1bc834306ee1aac19f834109160fec61587c521661e2c3c78ead0ec620ac24e84c3097a01345c5884d0aa605cc5cdc15509a22e5a5c5c61f17491f16302873b09fe4b442e0c54709e71274418879521650fee2458bc907f62ea40b684f3007612f47d843fba5a2151c2b28b8a83ab2b3404d87c515863cf4561860501122e6c1fd87930f1e2064415849d0b82402461581d5178b203c30f8bc483ab07545e650098c0a30145be861f17cd1f16566809b0f8a2ed4947928903aa317c4828bb883ab1814035878f1056127424584f3185602241bc8377098612f4026884d03aa133491e41d58d661aac0ea85528f8b2b34302809b067a1f1460a8c5f17b230ac266818717ee2e441af819d056628fa3e2c09b06860cfc1a0848b15e642cc3c9878b0fc21db43b1803b05663b0415187c505b23fb62928c1b83de02a2579c4c315e52e7e19f83411d820a8c60d8c36898f13fc1a1833f180a131c5d4817900d61e4c3c5876d1d5a05542688fc2898f052c0cc85af173e062c7f684c69f6342346074f998a8e44fa7c7cbb5215e2e0279ecc15007e2f648b49283101d0fee036806b22d20fec5e6412386860cfc1a0848b056642cc5cb87930f16195c3b6876302460a8c01d8c1b85b23a7a5c0cb81099a306a632cc65120a2e9415e90dd0f261f84796c8d715bd31965fe82bd21ba1e4c3f08bd391ae2c4a5dacba9120a306a5cbc33f06820acc80490b297172e045e48b8582fe131a5bcc4d909d619ea576c4cd09162de40c384f3007612f48468b8a959b026c04491750cea1c6c9018aed159a2b0c5cd8c15172e00fa566cacd120a13345cf8b97170a42ac5d64b97867e0cf45cb4b9f975242ac5c04b9b867e0cf456181d517922f345cbc2bf03224a12576c09b067e0d0427f86770ca23e3c15982b918092b3619f833d1866306c15f806d0f262064200818b02f22e5c8558bbe958730cc60d8bdf13c30afc407928300d9075626184cd120a0de41b7837706ea122c8b481870be21e4427987d7097a1dec02687cb0f62075409b82088137026c04489e116b22b2c5618b6709ea19dc3028b7d0c3e2d42565c651057246847e14ac38112026c2618ad293c3026c420c0892406181430f8f3d16a1209e29181e5014d1f8e06d81668f2f111443142358dce3bd20efc84120f5048e63684cd1735027e37b86468137027c04d830306de0ddc35586b1067e077c11a809f0676026c0918343067e0d042459057057201b44de878b0ec600ec3f183351db611143cb47e3857201b43c9876d067e0d0411fc2d9054508d604f833b0136048c181836f06ee1aac358833f2022077e11b861f051a19d419982ed10c626f44d689e10fc608fa04fc09b104e027c19d8123046a071c96a81de846b026c413809f067608d4199833501420a24235847b009e2b0490342358136209c04f833b02460cfc1a0833d093201a416c82eb05da4b4c23d833904ee08d45668ac30cae0aac15b92bd048908d623d8339104e019474a804f0146135426f84e30cf219dc39c872b0c1e1b2c11a80e1005600e40d48fb1043d077e19d81df06660cd4235847b15822f7c74a890503d22e7a0efc33b05b20bb4969847b03be076419c8e95157e) (ReplayFast.packedGroup 6 0x43e25acc27f1e692d56119860296a315fc8214a59878605bc52c431988ba0b7415883189697147c8e74b47872243625a1c3450692098257cc3bf05552bb60ce816495bf046c1cd4ad390fa1f12566c44d05f1206e158881a8f8b195c3e243fb8a3e0fea565c171025a033c80a4ac98a4607bc5668166958f14940f78f9c94cf168c5334ac385b2462a560d09116092afe13286ac9507001407c4a6782e21712530c0190a02068c540809500fd2816280927093c314042d481b90ba9241614e8ff884cb0a1c13248d781be059a43ac501034621062d785da903711740b783c306323f3c3fe480f81b606748e047fb8346058e2d781628ff316d43f147e9914e46c48c547c585ba1a323bdc44909111da60b484268e3b17642eb85631fa11bfe32e92d88dfb16bc85d46b3830a062c6d942598dfa09640bf818d1bd1096637e8f031b59093612c824c8d63097479483388d5b004486246ab830a064471a45c1838a1f8c0e0455382f6133c76880708a6f013c8a744cf8b4605ec2e344cd83de3a7c263c01902cd101626c84eb0cf10fee37b86f900a612ea1bcc1d902c504f6163861f051a027c12e834502790dde1bb8191031a36ba1bbce25031636d21bac1790316327a1b7c1790786309c038435b8a12141c68242eb856e300a09ec0b1210a04f417582ed03be078e2408291067104f60588edb014e0ccc02781e2824f0b2c80e40d9809e07cc2c380d9027a049a19ec4ff0e762f14182c2cb11590a5e11790be850713fc866425789fe19cc27585d28443135414b41cf8a460bc40aac65d1edd048e24d85ca817b0d141a3842a81370d2c1a38164811338540bd8ddc809b022404d812316b205545b384f5017a0134156833f06820cf40368acb0f261db440c81cf16a20a8c110840107fa1c6c183830b0ce6095c1288a82844313d40b4819102f22db45a3820f8e623dfa0e7c04d055a01b43c987e1017a30ac96d81578c0a4402091c089013601341688b51017a0ab403687930fc2048a0aac09b009a0ab404483430682122c03687930f161db43b1803b22b61dfc25e884f16c1048e46b8ad2817b026c026808916aa0b2c5ac812316ce13d40aa8169032206140bc818b16da2d2c5a38b43017a16bc06d835b2075055604d808916aa048c5b384f5009a0b1c5a882cb16b20ab419f8341067a01c426787930c0a1db440c82a90802194484341238112026c0268b55058e2d441658b59055a0de41b7834306ee1aac3588341067a122c0368b7d0f161d8c24d820e8137026c026806902460c0c5cb865102aa0b5c30f8ee482ab0cfc0918b9709a20134156806d0f163ab41a1848b06821d8c01d81550a321e4c3b682a305b202a40e381570fc20b440e78adf11ae2e920e7c09b04420552091c48b06820d0c02682ad00da1e2c3b1803b0f2620643b68155013616ec04486ad06ee0dd4355833f067a073c14182a322b6048c16c82e90a6e1fe405a8839060a2f22141c04d01360554156806d0f26073c28c8ea1098d073e3b687e109fe0ab419f834105960b4439d8be705523aa432886fe82ab073c141809b0e620c0c02682ad00da1e2c756879310321db404d84ff06860cfc0348b9722b60b5c26883fb101e101459e84cd02f20552266c33b157e42e45e0440586762b0485c8be287f70cec56390b9186d0a0e04d8731009a026c0e78283098e122c1a08343055a01b43c5876300763fcc27f804d058e0ab403687930eda1f8419f83410552456c3288c010dfe3aa2141c04d055a01b41a0879310321db40e7809b09fe16ec044837706ea0cfc151915b05d21fec3fc883907f61cc414143fb8d5a1aac19f833d17b200fc182c1850e3a1002141c81b00da122c1a083430f161d8c2dd86b306f20dbc1bb86ab0d620cf4034820f0a8e174c2eb85af0376039c2a9420f80da1e3c41587930fc2130c24e84bd0ed21fa443a8283048a18320e7c1cf01361cec02682d109fe0ab41a1833f00da1e2c7568b9709a219441078155047e2e9437f8c2a847f069462b420f813613fc39d81691f01073e04d873b09fe49e402682cb182a026c39d84ff07f5026e502809a8247122c1a08343009a0ab4036878b0ec600ec60282c7016a466482b409b8136073c202848b06820d0c02682ad00da1e2c3b1803b0f2620643b6833f067a133448281230f8a2b245d683fd1d820a8c5e082d906161494438820f1de22972091c48b06820d0c036878b0ec600ec3c9876d067e076411f82a302460b640c98304899b122c1a08343009a0ab4036878b0ec600ec75687930eda0cfc5cb8ec10546134463682d91d3e071c0ec8157177d10160e7804d055a026c1688c6509160d041a1806d0f161d8c01d87930eda0cfc0ec8197047e0a8c09182d9060b388c05441cf81360c0c0e78ac3120a1014182928f13c22eb2202cbd913c200fa182c30315861704245834106860134156806d0f161d8c01d878d108a1e443eb879310321db419f8b971d820a8c26582d9060a203c7f68be2860b0cfc1a082a3179a2e7c2f89255038e47f20e7c04d055a01b43c987e101360b440e78905060a3cb45334305899a013416882ad00da1e4c3b687e1067e0d0419e830517b22e445fb8187033a0a8c96d83070612295452e840514c10c169108aec839f01b43c987e117a62ff204dc09b039e3e3c24583410686))))) (q (q (q (ReplayFast.packedGroup 6 0x1945868ccf1906049401f814d8e7606dc16584ff203a0c1420282210c1e186c27485db0aba0a0a092c185058247843c9876d231a30dc8a140cd8016033425f8cad1906341c2a88125056e455441141259906333c8058cad007e07141a791e10f1e3e3407c80cb019e32fc068c5b503de0582066c00b097e14342468ccf195a320c27f80cd05961cec32b82b7205e1e2c3c7877d1056167480e860502490336667817f16162c3c286848d007e0b041a791e10f261e2c3c787910fc21db47c687d70cae08bc1b79143052e1df47528245197e0efc1e083c505c616743048607019a010494780f9009604bc2a640cd81960344066816710761ddc0e383a7075a081a005c48d1c5233ec021814d015a140c1668083010208bc0b4800d005a37340058e871082068470080cf0b461d9c3e08151038e1412420d015037d002e8d681a3007e38045c580cf0015053667d80431c52355479888411d0e45a40c387930f2a1db4973850d091a195c15b80412286139406583bf029a16745768e00a5cf355471488411d0e45a43c9876d0f1600fc160850d243e450c70092d1877e441e0f787f8908313fc2b292ed09fe2102798ccfb1c523554021850d091a3734096817f1e623a1c8b487930f161e3c3ca876d04263e340308fd70196033c7008657056e450c27283bf220d3cc60bf8c3f09fe4b9c01f8127060a1cec30d90d50aaa08bc15b92d100e23804798878aa5db06dc182873b2225210615b803f10823aec9094841807e21048a192eb87863802974c98f249225da973c17f025a0b04909834f0f1e3e345c580fb1c02151c971c5af227d4b8606d8aeca5bf0f0c8a152dd808616442cd8577025212c4030862f04ee193296dc005055507b62808065227616bc0d181ec8a5f13dc29750718b4641c482052d983422152140c3af05014b56371836ca5a713840b352cfa43e210a965c17923c14afe21284230e7606f243fc65710fe0a5a947c181069e03d2944c2d9052d450e1179142a50f0d3c1244ea583160d3c7528070a50b1cf42f24b27819e440a29bc5230a6d2c965938b2507354a0e15a803ea4f320ac24e4dfd82e637f2044c1870111154e38d85529b5b1be42ca4da99b5205e40c88dac867b06dc19e527389fe3eea938c15b037508d611a928d0ce90ce6165833888af0b2c22b523d8aca44fa841c0cf2105065e0b38161032e0f4a91cc9c3138948b60bf9209830e37627e2d0111f89329e4cb85291331200e401818702da33025ffcbc7030e2ffa1bac375197205cc6534153829e054c002920789a20aa2145c5550a890a161458285073522a60e488a9242947f62048166a39f1cc47c046b1858e1ac28dec27104e60e6a02dc2450002016c07a50bb857242ea358c28d0c3e1ac490651b1866246861c191a0881b0a3430f920d04ba1ab48ba840ca3470ae401f51a187020c028cac4870ec14636117836ea2f70b2c33a873921a5456e1df9142a2ab18145f9514f8656193a7a5c4ff0dfa3d2c227812707a6218c330867296cb2d8c5b286caa22713ac2ed4ea18cae3a8286cc0db03260412866c2750c8d083e27f820e9e5b187c79650c5a2ea16dc79b50bf8e461b2a85dc2b719ad42b6146861f04b941ee39d84ff0cf541de15b8e12a0df11f482bc7330ec1200e4018cd0a087112c34d46b38d6600fa81dcb531d722fd2600c34b180140be0bf80709fef06747fb433988fa0ce280ac52303de028a808c6f70c993dd628c8f74a017061c0bf8caea01302d429a4f799d2e191a23ac0331686006c0278f78866f11d419b4ff39d2a193a420cf4b0dfa40bc42047e383de1f8a5f1c34517c53fbe0278e94986f30dc65f4fed9dd21d7a405c80b08053f567568b8101513f0e34e84eb0c763ba42c390429f6316d47994f9d8c5e409a7c7c19102f2382a7c3cae11b5e2bea7bfcc4d05db12fc58641df8162209c17681e517524564028852303bd12061d7918c83bf458c0ef848122f5208e41190049eef07747994f638f2a01b279ec82d0f5603ea798c0cf0ec52e4637a869c9703071c0a7461986be1862206c40d02c9175e0a181ab0aca2e442eb461997021862796c2c324593c0e37a875e9d5343fc8464c6d8e7a31b2750c51105ce228e451806c9d3f458c2cc4e259636059a711c1a906be2e0270ac6230dc609726dac6390c9936be1e181791f9e41ba636c62f0d2114ce26f84d70a6531962b18f30901f0d7c407446d88da317e3a7875e9083067c4204c5784560dba61bc3bf0df930ce16c8ed898570f0c7e74c278b6a13320b1c19902c5175e2b285d6982b1114205c40b10c52f065e08316981f15940d585d6980b0d348ca4379833216bc1bc4c01868a042a5fec58723792fde1a78a9497d718bc5f3d0b315a61e4a5f1c3b307352f7e2d18f8697b3462c13a87e897732ee47f74bd38786464a5e6c005203d2f2629181e501511a5634a8646978b2eb48d19040978309dc7ea4bbf838e229a5dcc00d002202ac0ec8195257d2ed60559158843f028c00c81050766087a5d6c5a30aa205dc2e24ba98df21bd42f44ba585ba195c117901e973f069c1144b9ba2c614dc7b14477835211dc1114b978e6a1d825c8d28d02112e2e0b7812d069e3dda5c2c3bb02912e0601291c081bb156406e4b7d82fa45525b6c57f0d952d9e38b83d696c305d47c540dd81ba) (ReplayFast.packedGroup 6 0x3cb630d828295db036c1e78aec8f7b1ef48204efb8dce1b2a14ed09119f10a2e2c0828a8017002c21c829c9da33b442e5429d829a0a742578cce8b8312fc714414da01a053421c800a829b053414e800b09560bf42e084bd19fa40bc79682b71df540be25e850d091a49dc3c9878b0eda043c77d865722861df41df85a3220e32ea2e0c4ab053a0bf40a6800b205e170415c90628b83002c14e8d07030e01c43ca8d070a1a123432b852309ca16742d18cbf1cfa07bc0ce88cf0b8141de80a8c749e5b3cb415c8cee829b053414e800b097a2c0457f8f4b84ae48f462bc61b2399049630f865f024a097a0a6c29d0016320c8178033161a2c44032828d029a0b1c30f803f1e96097c15c8c57197d4036806800aa0e302b42a64bfb856a40d214ec4c1001612fc5fd84390539418e796803ea09b18ac80ec4fb20f13cb61468f2ca01b02b42ae4bfb89560b1c019867f051a187c12f823302491ca603285230b5237dc39449c38c3e095a394c5a909fe159406e8e570e6e1ca2420c5a9247912be25e8cca878b0b3405685030102003480a433986720a445fd41fb8cc20f62005c1fb001602b428182cd0102020c837800d1081002e80e800b03f612f4260900d209a446c0568501097a130487181a3235a33bc1e282b5059a270a1e2c50d091a33bc65d82b5078a00ec257852321b621fa826d11b1951403688d8cd8824b08c487e400b824a40740fd80ad091a36cc6678e1317ba010c0058edf055a0b2401f83c5201a379a1e2c22f0789049680e81fb024a2e546dc800b223602b48264125a03a07ec056812520c641348175063a03a07ec05684bf20c50496056907119ba40bc0929016a0e312fc88d829ca0c70a74826d0171dbe0b2480681be853b0a74721502f99ba2c44005501d83f602b4771428b81c60a2a7f7c4bf1aa93f7e0f785ea9e6349e43c74caf8aee16625fdc5231fbd2c2e2da81ef2099295e1638a558e624832529c0e321f107ee08781fa948f1c6c2e54625858e131a190c28d0c4a193a0fdc1fb064212f4236c4bf19b90c860fd84990642002c25f8b1084af1cc427f825722d619ca190c4bd03f707ec2368a471a7e384c5fc8bfb0a1a13ec956861d0eee131c2b084a5007e468c727800d24261e2c90f83211bdd291e2608af115de13ec30e84c7094a193c006828905220cac18e910901411f8e15684c7a0c64ab2236c4c7098211b235cc70b0d9519262b0913e8c431874324446d898e07ec2368d3520ee2f745ed87771a6a36cc3108e35200a1e3c7c687930fc206346d9803f069e4ab42a380fb045e017c12246218ac213e45ee8bdb0c41129e067804088db07ec25587e3195e1ae459b8b3908fa129c2ab846d0c22291a236cb371672193c14482910a4611b48848fef14a5129e23e8b371672129c3088b0b0ec216442a18726894f2cdc59c84a1094e193c26a800d05120a448848a5381520c9405146b99a3a00fc1a781c51ac2060c33f83030d72295c52a86a90c3a220c52988970cf932be59b8b3916db13e42b086208fc7131c0fd87e316da2e545c98dd922d21e2c3bb8dd90a1a00fc5c98b9509f64ab430e85570ace1294869800d243e0c846d54b6d83f6131c3f1922d008604b430e82b700e21e3c1098aeba20201823f1c7e30c0f181c01f47e38ac2143416092130f161e3c419821325b91ae61b686e70d71131e0fd84c716da1f8c5758ae70eee328463b8cd1031a2b9c57584ab0cfe07146578cc88fc71f8c5688acf0eee32146398183159e2b44255867f038a31f4657c34f09f6187495686b90aae159c8698c378c9e0cac4c747e38fc62b7630e8bf28fc70714805806b0f221fcc27d84ab0cfe187495686b92176151c2ab85670fc614a461b8add195e2b6c2e5905f210d30de2a3864f0c8a0a2437b86410d8e197c869867306561c6c4c785cb069e33d235cc36d06ca0ed432386b9070619025b6d0bd03f52c2e87c8a478e4e1d8241dc36d14a11f8e4cc914f148d18869088e570c4218442c8872516d9131e0fd84c716222c343bbc4fb0c3a4ab42ab917a898f320c6678cad02fe1434246803f058247843c9878b0eda195c88b84c68c0f0b2c30e901c898f148c8a18297077e0f0c16c8cbf03de131c05441fb83f633642608e4283f707ec260829c88af0b2c39d901d060a101430d90d50aaa44fa14ecc41001507ee6658c7f195221243c9876d0f1607ec8378cfd18fe071467782c10a1a450c90f83bf197607bc8cb41fb999632a44248793103205fc0fd87310ec21164197847d065a0c9c241864f19de0d9430282c1069e0ff4545829d1d4907ee66588490f261db415b829705b207ec22b8cee83f70adc42481578f2608bc3f0834f1d4a03360ab82448017002c0fd80cc8abb00b42a6c50322590f1606783c30ece1fbc8a141fb897e07ea1e0c76d05c70ad496f41fb815a14342468ccf0a060b3432b8083010200340168cad024a341c2919015014632fc0e39070824b05a48d681a3007e32fc15a834f019e0f0c8a187ef0fe23e343e1881703f64a3a066c00b019a049425f82e2874f104c33a42e3999e320c683818705c614342468657056e01c43c9878b0eda1df48a1859d0b460efc9708cbe85c7320c6678d07030e00fc8f087930f161db4160850d091a195c8c691430efa32fc1df859d0fc5049600584bf019a)) (q (ReplayFast.packedGroup 6 0x71c3fc4123899a157409789ed059a0d1c1a284c302462c545138f1b021e2bec56d8aef03020d3c15a8a3f1522068c1e18ae0824727b42618ad50a1623c4249848b059a140c03183450be238fc95288db13e605a401d90530cea19dc58e871b0ca20b9c047879910b620a440685cb024640042d1854715b63e9457049f38c3e2bbc56a8389071a0d1c95289f3033606cc0fb8ae115f6072415a83c314d127ce2dd84990d7a0dfc364838d029215d42c949ed93da40a457f49ed859a27b44f9902916b927ce2f8850b205227947db87990f3a1efc3eb8ebd171200b4952819b03662ecc61183c322fd27b681482cd06fe0e341a28c43144e3c6c0878c23171205245f789e7869e0ad40968a1493cb0d1c1a581c703920f2c5d949e38cba411a2aec55d13b640a45e841558a4205522aec4cd13b62f445948b4d15ce13045ea89e300d648dc2ae8bc7209a2dea4f1d05120662f924edc4c315cd1c863c9876d205913362668720903f02b484d472195ce207c0298720903f2b9c846872189822f522aec169031a05cc5f08a5117411336097855d103e424426684c10e4242f46294721966a17c40c391690f1e1e447c687d70fe60d1c1a58439255a2e342a3812d1d7a03dc2e281c7019e16740b38bb6899b01942938acf0e420bc44ed8b150be2061c26691690f221fcc2e289df8a8e4ab2266c3470b3a168c2668ae093b7124427c92110ac2395c333902a904b23c44128afe91e3130c77e469d8bc61a72455c4ff1fcd207e40f8aff212220962608c3a903f130c25e8ac0903b0d1c1f0455d8aba04ba409c347068a2b845778afb0ef30d3c1e189d68abb02b42ae877923311576056834707c24244056852706fe0e341a38721102605345db855d02922e34096897f078630a41648edf098630ea409c5270e42130462c4779801a1532390cb1d029a2c12318c4c1166916961788525258d109e0d18a5087c316d456443cb8b6a059a19dc1a514a104be5e5838906fe0d141f08a01165a0f2c24484270be2307439a85a911e22e0c0bf88490f1e3e34097898f034a2eac0678f9901f104be5e58a01165a0e241bf83cb09120f8421385f1183a1cd42d488f1170621243c58ead02fe0f6c56286c707160cec1a3812f132227940d286d91756420c7c581c70b4a169c4128f330ef2308460886410c62278a097cbcb14022cb41c4837f079612241f084270be2307439a85a911e22e0c424878f1f1a0f6c09788ab06a214a44fb43518db23f02097c17f100a225c893812f0836266a097c73513f20f6c05e81a51756271c067817f0db20adc1a8913f025e4122213c38906fe12241ed8b2d17960d1c1a289df13b6109c4fa87050db21c7c4558897068a276c89389f2884f1cd420e8c1d030e265a1e5cbcb14020f845118c070e42109c60e85f107961ccc4fa43cb868a276c1cf834713be10c45968bcb183a061c4cb86330db21c1440f881d100a204c1a983cb01ce052c0de442797960f845008b2d14461c846038347068a16ec21389df13b6279c38286d91dba18ca4f3c73513e9109e6038347068a081410187350b52109c21288f1034a0ab45c18bab00de033c3c78f8d1f3203da390cc07068e0d144ee89d913ce17c460e873513de1c1436c87211156225c89389ec94472f2c5008b2d07c20d1c1a28185143e288c4ee89d913ce0fa42f889ef0e623072511ca01165a2f2c0c283db07c20d1c51185f103fe30742d48a2503762b245ab928b15e928965e583e1144617c44208c1c94470d1c1a289df07ba276a500c3e117960d1c5008c0714463b8460e85f11dd6066c7e48baa94472804603838906fe12241f08bcb068e0d145118c1d0be2277c4ed83dd13cd288e1f0838906fe28042448bcb071a0d1c51189df13ba08140a4897e94470f841c4837f140212246038bcb1706060450f81a307862eaa50fc347068a26444c783dd132528061f08bcb06fe0e3450081b91dc229445c18bab15ea05240b58eca94030f8450081b31dd528065e58c1d0be22e0c1f08bcb06fe0e3457a8149025a260a1f0cbcb0042149c1bf8349071a0d1c1a583e1144630742f88a5b018e2bd454b8b830292060c261812d1816289450088ff006201dc0158a19012e0a5450f4a97836600b4549c2d52549298e067908894bf16d40d0809a94b7149c0644a518b5e026a513c1b90e760b5405e4a2387c2149c92d80c893ff06e42808eb287c32f2c293837f071a0d1460383e10be230745288203040a288c1ee83df01923d640a489ff00ee2852511cc070a4e0d1c1a28a27144603241bf838d1eb20522513c5a907ea0dfc1c683470e6248f40a48a2694a32f2c1f085f1183a16a4603838906fe12242938347068a296c55484ff0e62176455a83f714a1296e5e583e10be23074603852714b616a41c4837f09120d1c1a2834b09fe1cc491e85d9155e0fb45498077018a44140dd4a5b97960f842f88c1d180e0e241bf84890a4e0d1c1a283e707ca0fa43988a6314a341e454b43e1980e0e241bf84890a4e0d1c1a283e1155a2acc1f383e514be41e454f43e1868e0d141f08aab07e60fc452d907915350f861a283dd07c20f7c54a8a5120f301dc064506395ea1a8458e502f857201c41b7878b000a3ab48f9441f85960a3430f920d083e0972806c0530a3e12dc31e8637092601940878039248d) (ReplayFast.packedGroup 6 0xc0c1c580750712025417c412f99e60c5203ac0bd06060e241bf848900ba01cc293838b047604bc22e829b041a01d406282f7036e273433589eb0d423fc41a4c2db16e501d6249838906fe122403a82d707160d1c1a2805311b6032401981b713b227743f488a70ce20f9c7f39271143d083605e805d08ba01cc1818527068e083406489dd07860f845db420d86060e2c1c480c505ee08345b1429b895602f4039830304760b5c8398824825f01cc59780bd02b62bec036878b1d5e1304614812f16b6142c448412f80ca01cc05e8afb060608ec16b849300a6236c01b812e8477149c05e807302b608ec14d830307120e2c0648afb098230a428f87e90cba475214dc30307160e2406282f71ee22d6a11dc527017a01cc02e815b06060e241bf848908ba03244df415b80e602f40ad82b305622cba0adc073017a056c1578b2b01362cc40afc4c3159d056e15980bc80bb01cc05e8b290566017204dc03705a227b204ac7331f05017604a8073165202f4181852707160dfc1c6834509f641fc5bd806d0f1618740648ae7029241cc5e3829304fe26d44d588c712f208ec074805d0ec502564ed8bd080eb01947a6407380ea0b5403a8073017a133481486bd0d9202545778aff055e4764513802d162a2b6c2ba855113810256039837f071602f418184cd052640a404a827f055e269a03ac0bd205213340398075013604be2618c22813702f4266807300ea0dfc1c5830305260d1c1a2809b08ba2f1c13f89ab07ba26b204dc0bd20521334039807506060e241bf848907160a4c4d7827f012b130c5f7407586060e241bf848907160a4c1a28ae715de2bec15d845d137e04bc0db866f13d101ce03180bd0606149c1c4837f068e031c039807500ee025404d8ae115ce0b54244855d15f5026e29380bd099a0c0c063807300ee018c03a809501360ab41bf838b05260e2413f82d50912057c5d78ba108ba056a0afc0bd0a4e133418180c700e601dc0318075012a026c13f82ad06fe0e2c149838906920d2c244815f0536240c01580530ff31304614429b979e05ac0b88b871e2230d20afc347068a0f0c0ad8a3707e629fa04dc30307120dfc1a38bc7174e0b54244855d17d902561a3834b02be026c04a84e711b501ce05e83030a4e031c814806306920d2c039829b0056014c412429ba052124c4124073817a1334016807311860a6c1818aef055e1fe2461c347068a1ccc21547f987120dfc1a383450912290c57d429b817a40a426684c3071a0dfc0a4838b06060a4c5e88bef15fe2e2413f829b025a310c4fd842702d62eca2aec45d14b1133e1e18bb2899b0b4c0178349068a187c1314425946601dc4d0429b83064aaa14ad17d0b8d083616d89cc836f0d1c1a289d913ba0fa44f741a5963a09fc601415b868e0d1453e8a3900ee26ba097c9af04822762091c22f250d02f62ae84cd025e048c0ad80bd164207242858389071a0e2c0a581f70a4e0d1c0608acf1186268c7db83c30f422cbc165899f05360a544d083010cba22b459d85a309c902f61c4838d029607dc05e81a515aa16a42608f3316c506960b681c9251602f41c4838d029607dc2938347068a03044c389a307862bec16581b708fa4afa05ec16d017a142c0e4928b00d61e2c58a8eaf1d5a22a2086c2c713d902f60b6814b16de17c42d180bd168a1fe42a3810d03820b2c56a85f102da0d1c1a291690f221f5c3f984cf0e36109422c820d0252300401a81a48ff31714430879522d104361a2834b021a00d44f941a589862d7205ecb6f0296039c0678849037a1e2c3c88ead0fe647cc2678b5b0e360b2c05e415b824604bc2ae84cd0a4e1fe407381a502b627940de89f693cb071c455c34706960f2a0adc7f902b62c8459d850b11563edc56748ab8be21e743eb8ebd159d056e3fc88490f163abc0ad86c31692142c7ab808d114a2eda361c5b50135056e073852707160e241a3834b037a07140ad816709b21b0c18082cb080a107406083348d870b2c399918482b70b2c033817f10921e443eb878b1d5e056c361865d0a42422c4f9852110921e2c757850b01220b647b746c38d86142c0488f5714020b9c62c46c3868e0d145b785f104161164324c7330849069609784cd0aba048c3fc83470696279452885af034a059c0e388ab0d8619245ae8b31188e308c28582e70cae0ae445146c3897a1b0c2618acf10921e2c7578ad51403142c452808c8d871b1c36186bd0d922d9459a8c2918b227e615c8ea091570d2c1a385af02ce071c033865d115614848c888f116ba2cc461d89f9109127963fc80e70a4e0e2c1c4837f071a2c945a488490f163abc4f28bc30cba0c140dd89f787120e2c1c6837f164a05fc07380c102923b2c57049e59ed62b823fcc7f913ca0d1c37e88b71766130c57049e589fe0d1c1a58b23168a2ddc285806714a216bc0b481a502ce2e1c0e382b900de1e2c7578f5701222e341738fe717391fe64fb87f916462e645bb818713ca2e2424884fb20e62dfc03587930eda40b48788b9c93cb130c56d47f98ff210e457f8b31188627940c3928a93f339c43c547f98ff2130c0068033159e23c4577884f056e3a8458e47f98986142c1a38acf15c22c54478806722d2124c3c587f911b527de5a2843913e72d742618ad493db0d241a2862b04c51fe601d8eaf011a))) (q (q (ReplayFast.packedGroup 6 0x231e0e48f5691230abc5d2411d80660d7c131411b8236047405147e99aa234640bb8d268dff197c30145d79db6114c0514593834e031a2a1c179057e01c2090c54302420392267c2b324ed0d263e387f51f4d055e02e8c3e821b00dc0864095838e1cba03ac1ab02860252039c07300ea01741a48c0b099e2cc41a28aff104a25e45f782b700da1e4c3c5876d1d5e055c6238f6b052e2d7416c80b123150d261a48b310b260acc181838b15fe209403688c70f16311c3f48eaf1ed62d722c9c3490606149c412909101850d26181805d0692164c0558aff104a13345ae88c717de142c01e82db188e223c75582968b27140c1a28ee302be3bbc5f78c23171203141a78bb311220654621818f131d133e1a4834721ca0b3405b81ad032a26f42678c2286930d2460582af05622fbc6118423835a439a1a4d0e5254206b45f782b518450c761a2834b1e5d055e32e86ff1fe22d7416c81098a163b9a04ac565021101d6039807508460c7404a84c302ae0d144bc859300da1e4c3b6834512f201a402e837f069620945778b151122175c4d3900d05b23fd41a4431d80ba02542618afb02ae0d140c8806b0f261db44bc831d01622094577834921d20c947fa431d82ae02542618afb068a25e42c9819100d61e4c3b6882515de193c91c8645063a18e48c583488b27130c85d442380e601d40ab805d0c0a108c2618593036206a458a85ed15b5164e0ab86050986187c85d805d02d2130c57d806b0f1e20ac24e8547104a2bbc1178ea515b6050c2c944238c0a01d40ab805d084626bc15682c700da1e3c261882b15f612742a3805d068a2bbc1178ea523e22b6a4d7c05d00ea121c03a834512f201d402e842302ae0d1c1a284c315f642ec52149a7a1763e1a211c347068a11ec16584228ef316d41a3834b0ef1055e4d1805d09862b3c87281a7016e06b40ca815693470d144bcc2c7215901d603a80730986418c46388248f8b140c0558eee80eb25e403a88f082bf06b490b407580ba0e2c0af807501561fa203ac4c315ea2c7456a80750a12267c3e2879e933f229404747c590fa3e743e2415f933e057c2618af5163a2b544d0c2b31d41267e02e838b0712014c17c8bc892f3231c4784903a4460bdc7f848c78a3a19741c5838923a9230e27f8605185d22460cc8a509027168c3fccf970b9119263cc8898836f0d1c1a282c9036d18c62808fba893f033c8f943cb868e0d14165864885d70a6c106415790262b6a039c0732561026e0948598812b01741a38345013501ce02e8527068e0d140068031006e01cc0ab809516422d4c15b806d0f261db417583cb01370b2c04d43cb95aa2d5c03a884f09822d8a175cb2116a60adc56a838b07120dfc81a865107960a4c0618b5705ee09fc4d441b788f6108a04ac07302ae06dc006809505b60b9c30e8bf318422bd442784c11821025627d803700620034293838b07120dfc1a280950c3a213c82982ad059601b414980c305ee1e2c4d489c913a63abc120903a812b00dc018838907160c04285805d0a4e0dfc1a2861d05d60a4c0618095135227244e988a30482195c60142eb868e0d14165847b208e108c3288169114601ac15b82eb0f16411457741b78a16055c01b8031159e2cac01e849f011e1e643f6861d036e2cfc80782af17e62cb224fc2e705b62cfc596865d07970b2c8234157893e01cc0188157164200f42858b2f006a2c8c02e838b07120dfc1c68631167e0b9c04787991d5e1efc1e581c70c3a484459d904103ba2c921e5c03700622cac01a8b23069e0e2c1c4837f071a0d1c1a587a50c3a4ab490885471676063c07c80cf07962c92318c157093e00c4006884f0c61055e24f8073006a00dc0ab8b5316fe2fb4285818b00d61e2c7578ee705ce300c2608037001a213c5fa415780e600d402e834706960adc036878f1f1a055c5a28b5b069e062c956854701f2033c5a485b50ef307740b3405b8006016a0abc49f056e01b43c9876d006a00340ab902d173a213c2608b8c82af127c006806d0f261db40ab902d1872213c3fc415782ae01b224fc073006a00dc0188491159e2bbc56d8afb09f60b041a7806d0f261db41a4865d045e3a9430286730e3648947618ae086932b548168b1c85371ccc16b423b84fe30ca0dbc65d034b1ccc106415b9eaa0c5a062c347068a1de205ec27f05ba29e204dc47b0c91025615982b717d101ce03992ad093e0dfc1c580370526193a039c05d001a02c48ac405d80e602f41818527036e026c04a805d018a275403ac2dd069101760d2889100ea056c02e80bd00de437411d816902da0cec46182d1174d069604a809b036e017403980bd0606149c3c68845034a0a6c46392550a12141c62c80c92315231e16e8c6e8537149c05e807302b601d404d8733060613fc7c0829b083603244e2429ba0ae01d20d2c3030535026e04a809b017a1a8485e88c7188d026e03a8733017a1a8444881b700ba01cc181852707160dfc04a8c6f030e231c623809b0c3a03240d282930cea26a44c4830b083626ba463c4c316391576292855c8477224403a815b047602f2448c073017a22443508095167d224603981b7017a0c0c293829b05b60b745908b3f0cba14947b7455d8192029a14dc0c913a908ee03790dd02d22ffc16888c2812b025403a420d89f6187433941b7817a) (ReplayFast.packedGroup 6 0x319a062c78b23163134246800b0086319c3b180cf172641fc26d886e811b04345fc8bff068a0d2c0468c6123a62e4c0628a9d007d023640e8bbb02f60adc03887930eda023484e8c66811b2fbc14b408b97aa022c3bc8bd500e6022c5ff8b0d16d22eec0868bf9011a31848ce878b1d5e3dac15b822f06ae319c361c2d902a91a7638d8f5c811b04345fc8bff068a0d2c8e98b9302e6033c2d4806b0f1e3e3404681b11eb502361a2834b23a62e4c01f834f1ff9022e5ff806900ba03045558b0d16d21b0c01e810d02d22fe40468bbb01161a743c582b700e11a767578ead118e3d846268fe51725022e555805d1776072401e8c6122d243dc3c58c4d1d5e022c88e82d90a220cee7fa8c66811b01745b48b0d007a2aac03480c11156071c19d8c6122d21e2c757808b1eae023416c8c4d0a22319c81886390d390cee02e8b0d15560dfc1c68347068a1bf419d8149172600fc096834f12f91b0e02e8b6915560e241c686c3177607dc0b681c9130d2ffe039902909e22cda5fad119001a213a5f7c2d9104d2f568dd8bd489e313c45504bed816e3b7a5f4c52303ca3d42408c81100d922ce17c8826808f011c4594be58092143c16f925e97c311744e64bdb9d5647425eac073182d2f3e3f690348c4f0d1c1a5859d0b4644145dd44a3909e003481884db0cca128c252853d1fb90f2631383c8979733ac63d818d19492f1e2748baa97873d0424e4bb7892a124426b85d90ae92ece2da92e09757135c33c4ba78da21bea044c2b701112e9672882b71ac52e7e80085511e792e1e12c8b871a5a347c0b58d36973b1c4c7664b999d5e1e925c6c2db24552e268488e82970f2e1c7868d16970f060c0b88d148ddf05dc692443d887a1bba5c1c64f1d4619125bfd2091b652dee02880a296ef06348cf90e101f50c2647588d3061223221f7c3ef1f8117d67c485f496e73e242fb462d89f618b2457c03f19de1304737437d8df622bc1be4b6f8a0619ca5b2cb6f16ca38ac0b78e0296df39cc6fc81711c3d2d960c4817d1bc52d8e26a84d90bd52d6e17b8fb905f12d5e15c8dae96a708c412f4a3982861fa651c87e91b5206346fe47e994721fa2240c26709012d360058ccc969334e40058d32968b136c8894b3b8dea1d5a51cca39167634540be8d1e967705d47954a39831636a2140c2810d9a28e2240c6d1090128e678e86fa909b01448ee4687877a492c8fc41218b521a1a05fc121007e02fc29a47438cca13ba28cc3e1185a029a090c1210a32394c300ca39211914662618ce2817f1d0c05f80c3212202fc01f812199c6130472a40bf8e8604840fc80bf0a3218047ca8e528243338c70b80b31b0a180472984f1024239643a18d41183e36ec8cf878b1d5e46e459d47438e8600fc27bc4f715411d0e67190291099048609087430c3a394a090c7431ca604847ed8d408e871d0c72a81211a8230246038b2c82432cbc0904b3b9ed6396a090cce300d200fc090884d8986394a300cb3b19c50de642680be824322dc6048c070192030c7ec8379024218021bcc5a90a4607941bc460180ca158430091de967f13fc8bc46878b0a1a1c7994b3b897e145c72a468783ce1a1a59aceaf0efa02342ce91b6965f14547af4743897e338a376d169030e3e42343d0df1d3d110634384410dda22bc3a14b2d8a06018c28d84930b5213bc89f865f0aaa158c14142638dd2098a594c0650a4a3b3a05dc0bb16512cae71f854c96534244678803f015a153401884bd19dd2c967728c570bb12c8e82a86350c892c862d48585211a3ccc8fa80551e252c563a784530bd52c163699127225e2252297c52f21aa1cb430d86748a5f19dc33c861b0c1e42fa05dc0bb0a3214ba57dc65722552bd6383873e95df0e3c1c08292879312448a383c895db1974290908a85430a843b246018ac213e42d485231cae43e436f860095cf16d47bb4ae18c6e1bfa35cc5631cad180624884f92322174c30086b895b7136481c4469876a4a32232c46906e2119256ac6d31e2a449a30ac4910c2a0a0a567cee321ce06bc0634ac9830e05fc6e4435187d20d420a6c1f902992b16246915095830abc936463f8c2e18fa0dbc1ad036d2ad606d9136879711f41e5428b8b6e0a2a530c00d14c12abe163920c955b0ebc94a4aab80ba2f6a34fc5210d3d0f1e0339094867f0cfc1e34aa98f321e3486e4a4391323b1c5214aa18a2a14b24ecc50713b222c254fc03d05ce474254dc4871523050c5cf4a7f8b52463a53cc485216129a60bd851103923fec3c5916894b742bc6fc475d890e1d724e9c84513a6210a528c60f1e5918fe119863f0dfd290e13f82af1b22417251fc657137d02968cc80a522e128ee4278a39801a4ac2519c46f05ed289e2718672944b41448b44a2385ce449250fc511228928560578f74940306448f046c79d2e09d4363839a93f73cc403849f7a0b61272097c2db025e223a4f9d1150f3117562d7819f0ba927be2dc8aec93db02b480b45c38a8e170a4f5c731119f10142ec4379919e0de24f4c5b500ce124c96049e59d560aaa4edc2d5154127663508eaf108649524e9c7bf1d5e22a24e0d133232126fe24585a30efa1e2c8ce49bd869213924dbd01503de0f840288acd014d26d6846800d223126be35085090a55269e51d8077136d20560d0925287fb0f0c7e7881507f9)) (q (ReplayFast.packedGroup 6 0x25824adc49b12c523f64b4849b12b503ce49980f312ad03be077893101da23f2693c95b01e624da623c451188d349627484df1a47111c8214d1f8dc215d268cd2eb007d345e228894688a7114c17382dd1b0d34560398c3e99e71bd43848f6699c70acc6a94157871a055a659c3c302a531be37288e0975b2eb487d81fd2081316613786408d0723a434188f6929f154488f491f8dd20db21f6c94f12950f7e1f683df07c624921f6c91f07da2552629cc53123e0f944974c5387be0f7448d4c47988e24741fb8948988f0f941f489249887135c00a8081083601fa4e9c5f113a50fd646e88f307ea235261dc00504891d0e29180650b661d0a1e4c4fb079130e617391ca986b34ac68e81771ac118560c591e086ef0ddc30a81850312060468f4c23a5921722377d1a52001114e73182db1b350ef61de845282e705cc3778d4881e303c46114bd1871a06dc0458bd09867111c1938ac9843a1faa1bbc3770c2a345c0c78d368c2b18545648c171aa118561bb8d30889316d42918fde87ab112422380a686470c8c30a415982b2113c1ea48ab881e22aa127c24f245130be10c87ea86530ee41948488886710cc2304355825a0d52616c3ab08ce3c8c3674c29a1fe12ea00fc01f001e04124cec99d015104e61d1813898470e8c94840ef81e603bc47d4c2185aa2e1a60fc6f704ea0e6a3bdcf490ef5307634b82750d35305e0c181891a313046160806c93a7142c4e9852a98131d2c7b68fc310dd301e32e86969807413c16f851122413006391867297ff1c1458244e189c23ed25a2c4ed16512c868488b2088a709b4229437986f22d125f7d09119792f960f2822297af050c2b4859a8697151c1a54089811243725d8c5d909c212cc38e417382e605fc5d8805e89671be437b84b2974705cc0bf805f17462ec603480e70fd22ebe23f9056974705cc0c58ba302d22ebc5d88603a152455a2d5cfdd242115b627c85ab0b5a3f74250856d09c213ac7e8863717ae180a38ec4ff0e7642a438e85d90c6e138437f8bd7803612da5d1c17f02e649f402f4ba181e60d4a336c5bd06a1199e333866d09dd13b62d584ed09c229425a7c1b324a52b7e168811c8c470e9456a42638aea188c1314ac38e461cb47b34a9d95de3f1a1b4c6e306d1157e157855e94bf02ac0af4a3b8a0600b473f49eb8a0202124f3c2b71d7d03f607e9248930f2c848cd908c911b154424585c510b221743be882b0ca241b4800429590b60a54406487f859a4a92401d13b0022223233dc5b502c118ae2a392b28c2b0ee413682928a272d3c1fd8bd686f313ac879910c80bf32cc8dd8de700be377c1bc82af0a2515ce34d871320a9156e2ad86148abf0b7443f43798ae637941bc8ddd0c56378c79f855f1bcd18ae2b98de5097e32ca2b9ccb30a2e379c1bc85139bba130c8398de286f30de48dd8de686f30de46f585131bca157e2608cb28a2728ec6f184c319650de602f8ddf06f209fc659415b82b62b0227ec6a117c90de665984fd09ea0de42898de486f313f42af805f09ea0de429a455fa05212fc6f144fd9bce13f42608de489fb017c6ef8de70d4249746b684fd1a4603245618ed889fb40a42618de28953211412cc7ed158102263c9876d1581017e659808900be348c2b98de3006213f45d18ba1059a4a94297861d09522fcc2af81be8113017c69185732236378a02fd1bb1bce01a45d0805f00da01ac0b4862b1bd20964044462b855a13fc4f5405f80be378c2b9d1bb0986379a02fc7930fc2187490885731bba08bc15b8ba3174237a421c8777255a369c6f08547069e091402f8b768ae72e8c5d0862484b3348c261880281130ab42dd80691bc6022412c8ba30bf613ec954862b0ae6157c08e90d5046619ec39586ca88a7114c56f497d8b661792455c15907a10f5620983d4903b02b43784765856a450a364c2b12325189e0dc9216884f142c2848d1287971c6c82c438d836e022c5ea8073241630fa1a5c605178506de0398627237606dc848834a8677195c28684e4864b017c37641b780e646ec5ea834512f22fe43138325166e0f2c166803f056a46ec0398bd50c4e0c9459b81b707160e2419d8301097e36d4626433b96d200f41a2897917f20cec1c6913918cd0e367fa834b897e3132192cb69068a25e45fc822f056e41a425f806d06ae319c8658c4c836f189c8dd807316d200f45ea834512f22fe4117848b0a060c942a68083005a05a45c9834b1776033c3b3879b0f82479455581b722c200fc8f98c60869746ec0398b9317aa0d144bc8bf90c4e022c35e837f0d920e342138195034231842ba8aab029200fc2a8812d056a285a192d1bb00e62da45ea834512f22fe4313837f071a0d1c1a580b7064a2aac19d87651776297c6e3819b007e2e4c0a489e68677143c288833b18991d960e4803d045e122c88e8799097e1d9462680cf1fea2e4c6338a9725063afa313c07323762c32303c2b71d410436173808d856e228a045c4f117aa022c039810d17f22ffc15b806d021a2fe41178bff056e01943c987910eda1fcc04680c51776148c3138c610b52464432882a90786181a313c0b115562ffc0b686270c3a4ab42a385c90e36453c33a40c5868e0d2c2da9104811b0d1c04683e1177502360868bf917fe0adc3c9876d103a08bc586808d0189207616c82f1052e) (q (ReplayFast.packedGroup 6 0x94c1ed830f1d3231644948919061610cc791929a861f0f6c4ba83ab12e613a426b896f1a8219347c2892906161a1421988890d49094e1298bc71bf60ed432642538dea09ac3a289550e2a25244b9849709263a643208c5912520e0c1858dfb06620f7c05f42518dea09ac38a89490dce25cc4ba849709260ecc12883db1dea37ec11b8253124a246432683eb061e3a6448a8929082e12044af425192e613a426b84df12ce14b42948251007d0c4e3728bb684d324fc24d8942843b1bd43a3826a84231b7c679420385f209b432641ff8c9a125c249838302b31d2c3204101803a0cbc27484d7043a1fac06482d50cf1028e4ae849b12d501fe1a286e30d95007600e8731014500a64b68af5128500760ff8029004e005400e88e30202028c2998f030406040446e81590146005426b808100fe10841fb83dd06f507fe0ff8029004e005400e88e302020c0c0518159040723541a286e30625056608088dd11de0eac0519127113e3c2c74d8633118a23640ac88bf04060fcc23241ff820223740808f030a6608440518269084207fc1bdc03f00e62b0a0ffc21104d207fc0fc837b07ee028c46c81590cde23144738435185a23ba1fbc0a311b223ac853830b11a50dee0808f0301460f74561834511a909a60808f03014612441348c0b15850c261e18df483ff07fc4774269919a0c4447541ff861207fc134810101460c4e679875e83ff028c108810113460fdc33188e511ba028c1d581ff11c223548ed88c50da222540ac8f0711b20f741a980e70e660712184c72d01450846051872d020208444d1822904d2028c27384df117e37dc24b84950e4e0c4c36542698a662aaa108c2110e66028a108c0a309ce009c8a08211147222fa108c5fb117d04061848029002a007401388e104d207e420c8211020222e447783b111d6238c2948b731e7108460148027002a0074051830911c20844370826907ea238c2dd88d503f217d41bd441984d2028c18488e10dc2084420c873b07eb124400a8495004e3cbc2ba426981460c2447086e1042222fc26b801500fe0fd4134841911aa0f6c24884950e6a23bc2ba83a501ce2b52134c497092a0c4c20a86cb06fe09a220ac387072612221fac4d7002a084403f83090146139c24b8491092a137c181848708fa14cc0ab88e1117e1b841898df70d950c4e27380270e1e1c940b285fa8423105410880a307ea105c3708313083a23bc07388b911aa236446683b107ca2b5220ec0a3083a1e5a20ac0a306121052108c0a30612084420ac8e107ef03fc1be421187ee0c24108831f11c222e447588ef11a6105c1d884410da62352108c0a3083a08442058489070e0dfc561440b87260e2456143f781461d5447b43f5861223821bec6e1062508663708cf28423084410c81f901460c2447088b9118a105c37083130226235407383a3026a1eec44f837ba24e23ba189c491092a173c2ba40f381e6243a184c30901461d5447588f711de0ebc368844106fa234c46c844708150c26464830918b223ac29980a30052009c00a801d11c61d54341852918d6319c561430991920ee42a384e909ce135c2488029002a007426f802711d6349418486970c8614c44ad88e30a5230fc75192510b350c263aa80a285030ae405f4269871212220b9c4bf11d1028e3b084d709d2028c0b98251882a19e20b9c0a3076613a426b86731bf619e2051c17311e6305c128831309ce009c46488eb11de235494e830f112a233441c80a30c46039c1348c4308fe106c20388bf02ca23645c385bb06a109a647788f311aa028c1fb845111ee1c0c58240a382e6094446488eb061e23341898309088e2354479837b09d2007426f83db0e0a0fa446c84511156028c5ad8c1d05f505ce1bd88f311de235460b8269117205cc1ed870507ea0fa4617844511b105ce14088ef11e6094446488d5047a2ab444f8f0b119a0ebc1bd8497092602fc311864d02e61d6446e8e990866234a0b9c4e709ae009c621841b080e22fc0b28eb302e509a612888c911e62ab44498f4504d23c7a140c251119223cc47788d5224e224c7a28269050123a625e8ce88e0b23cc46a83f9117d0c4e46488eb06262372135c497092a0d1477d42518ec209ac128832287ef2c1438288d884a323cc11b88e904a2094c47788cd07ee2352474c4e909ae19ca135c75704d623ca43bc2dd05ce362a135c5330dea00740148015004e234c47588e311de1b346a48c5911d21d1c34286fb1126227443b886904d6239c2948497092a319c2f986cb0b7a31ba6a4c6cd11d619fc37d889b0a5222143514c59892e124c62c4c178db21b3449c49a38052005400e802711ba238c10288b885ff09b457782fe87ef0fdc79a437b860623cc47786cd0df6226c44288eb0d5214a44724269892e124c1bd826704d2268c46988e911ee3a5c33f91889347125c249826704d2234c74c88e888c310c41f184608c4b268c3124c018cc230025e9c2b117a52e860c38c168dbb1b745d04d41859649fa69cc3a31e750cee246833a973b1bd45ce4d378a064aea0abc1b702ad302e0db8c0a843f1f7487541418282087a5becead16f934c61608ea488eb014423a46c78dee1b1a696c179205d25a615c918c86df0ae41b7495b91ce126c470495792b6255a4b1c029002a0074013890f0436238a4b0c96d0936) (ReplayFast.packedGroup 6 0xd06169920c8653184c194426b898209aa188c2f1181109ae2618e27068234cc13589e306a20ab47b18860861f005432e852500ca13fc5a28fbc84d70c3c7088e33062209ac6bb834120d234ca1a9c2e717b6403a188c30f1c22386c2618e27068234cc86e87910fe60c4471983518c3a197427d8439255a083490884a51b62151c38d8e31001e06341a1c5c90b3a2bb2188c3411a66386c1878e1121ba1e2c75685270192130c713827f0d424b141888ed91aee407490882d91b6238c429180a7038e07bc820805e8683130c8148e26863b16c43a5831d0c6a301a197c6a102b50c3e839830e8653037418ecf830e463d0a100c59b04021662135c527001609ac261881f1c4d09ae293800b062209ac293800b0986484471343118c3a0c3e2618e2684d7149c005867f169238c4043851300ba2fcc3278e21051a0a440c88e110986389c95684c7087243441958db1038a47aa134c28d1f41097e5a68cd284bb149432e82f1058e0a34919415b85ba09fc157815a84a7187c56f425184be097411986e90d95090e0c992a2843b09947b2421986820d0c3b142119f1a2a0a100c6e51f5107fe2d188f4836f05cc73284c319cd056627f85d481df0b5c297401581de135c26f852d00fe00545618757092a16443a3874f0b36047c3b083bb1e6e2e0a080c3b11e7103be27484d701de1b84372867281df135c26f852d002a03bc56180ef09ae137c29680151ece1d1c3ab4015802a12442498825187d03ce10d876081df12442498015187a135c26f852d1602130462040a38e8e3cda014c37f036e0c0c244402780e62fe200ec1a1152500560778757002a418400a864d20220404079802901de007427484e709ae125c26f80270926102c5618347071606dc03986410d360bdc04c81670a5a2fe401f8bbb055e0f0c48e401582b20054080802901de1d5c36f87310ebe11a4577801d153a2b2410d80a282b3187c00a4101860606dc26b80f309d219e4561801d202203bc197875e81e7005433780f281470fd42cd402981de1ccc3ab4015805203cc24886e1092a00543988574802b03cc00e80150146193c3228101065e0ee437b8d250e66122410d831d1585028e077875e80ff1be42c8402981de258405184e909be23f4079815907da0eac21b81010cfe470c34d802909361b3c44988951e8a3c1c39f87010e0e01fc1348931214e090c4904029886e0eac4ac8ba711263d1439f80290e02429c03f8923126a0c441f8916e82b303cc07784df003a13a4080869b0e6630cc2cd41018c9e316432240f381de1d5a078c8f11efd03be07784e909ae19cc07880ef0dea135c24b849509be14b4079810104321c9c47e89570a5200fc1ee845104d10406077849709260e2c0ac864481e703c437a870900fe03bc24b8493126a24dc24d8931043206dc18586451d32249a078c6f50e1201fc07980f10eaa24ba03fc497092a01fa079c75512a503c607780f104321d541f640f181de125c249838b0eaa449c4a68951113614a444286450c8219fc35140ef81de03cc078875512a103c60778211068e03cc4a286f50e1209ac49b84d709be0f74039852d01e103ce0778211036e1bd4384826b09ae137c07983110a5a01cc080866f123504061a380f107ba19bc48e40f3820203cc0778211068e1bd4384826b0dbe135c26f892f127a1b4c1d29127112a2274296894d1e0e21a429481ff172608044a585510be5080624884950aea0df439a890b07ce00fa0ffc0e706a619bc62941018eaa03ba079c0ef04220d1c4a386f50e1209ac49c897109ae137c3aa852d12ca254c29483dd01e31ccc01f40ef8402139c26b84df004e14b43b0844b01e225cc4ba89670a521b4c1d29127112a3c1c07983db08fe0d4c07380ef0836101c48a85d902ca3082077c9750da6449c44a8f07074a0f6c1a9876109be135c29689251e32246408080ee81e7112c01f8c47069a007400a8027065a2b24079810504a2166a079c01d065a0c3a078c7610896137c26b852d040200740ff8965074a449c44a8f07043a2f1c1968ac911fe03c41fc890f12c641e2078c2ad0db20d34302801d092600fc1a980f1097a03cc5e180771a99087689388951e0e0e9436c834d07b60d4c079840917fe2502079c0e704a203ca0ffc2010db21d841a6825312e20e9479c88951e0e07fc1ed835301ce2f1c20d891104a2349a0ffc25312e208041d28f39113a1dcc3b084e909ae087433c84c3089600741968ac912021c3448b821509120ca40ff425389be135c29682010a52094c1a8803f07d2345a1a8c5290ec2139c26b8493178e106c2ec89130b7e3a34189c4bf1a0d094e294876109ae13a410e8253080e19e2129c2010db2449c44a8f07074a14a410e83db06a6039c41c8761178e106c1288253127e24342df835084a70e9436e866d121103be3b083db09d203bc20d8baa81df039c1a6825101de243469c88f884a3139c189421d8ec2112c26f84d70a5a080400e803f07f20fa4623832d159208741878908843b125c24a8ef70dca166a100c4e909ae137c1288761089614b410e8937182e24cc49c85290df6225444e883910d2094c33c801d065a2b2447d8201120e0c3e10d9078840316fc10085f884a72f1c20d8407120e24b42df83ee84a31bd424b849312e625d449d826b04a225543a487450756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x339429384ab19b222bc1a782bb113208bc3cc87db019a048a464c195016e454a462cc651cad180e5808602917f0124444876b8ed6134491748b981563b8a367c4e70b3a222401d9158846b123402486cf09a222220f1ccd919de0ad40f1834f046a26ea150c0cf091a0124150888e915717c40e64895835a2a4a150c7990f7e3fa41508ff8911305d4067822f07861d9c3e08f8a90c314048bc470b8e161e6210acf59042921163988b3b0c051e5e28180630cba149427391c30b3a0c3c2d88f3720ea2dba20ec1952181085603484ab024a069c7758073083a01a425581251eda1d2c10a8473090a1cbc2f4901309d6161c60f886e8eb31484336863522911d2605b8a9a8beb12f42fa430f8a420c3a3a1c5b3092113f613b84fc87cf05f41f3441d805a01a42558125034e1f1428190e7254a0ab4260907f0e863be420e84bd19291d0e25e8cfe8e7f148c60d4735818e3b8a393c4bd0e2b130464a41258b8a049490c84c10d0712f48398c7e8ccb1304638444785b21572193cf6d064e3022187c5b30cca1242092c5c520e617141878125039a1a0c38a861f0a4e030439389d90e6a0b1c14686b122ba0ccc019844716a60c0239ac4bd1a851c9e25e8d588e2b12f468641258a4e3b8c09280c68a570b4490144898912211a187c30f20e61712187c5c5061e130425e8c7e86f7195c7f4430f897a073418785f109823d3c67e430f8a0613040e68f4f0a0e1234771861f015a33fc67e8ce50d4214ac4228847061e200465d8815063233ba187c85b21ce05a47f485a30ca2171c38d8d3684d7149427f865d061e139c8e1837b18ae09aa386c36d17ed1b3e36788988e171efc3f681528e13298495c47058e622cec382470784ae315c89f470584ae1d5c3078c570e8a319489f43ed8cba0fb429291c28b8b1b442e2470390023eaa380c7311676095a1fec2dd07f91b9e28080630cd716a4291849086f319ac1bc41f787320e4c0fb8ba88dc7101433c8b3b22d6174a36ec65f18c91ae639b86b88da30174051c73123fe2cec3ab85550146095a1b2c3b306c91b3e15782db179e1e62238c47118bd1a9600292868d3f0bc41ef44a9895226ba1e3c19b01b62ad41e3468f8a4247146fb45cf8cb62032232c67b08ca07122e2c5c50b9e1a3c0e684bd00ba13045688c7918fe1ddc27d861d20fe4ab42638c7d038a2e846398567069e0db461b468f8d1e140c1669053230a1b7c02e865d00c61a5e307866c8d1f140c16681cd0a0e017429390290d1e12f42608b0119b23254024852f01ba32a40c18a631976038c34b87990f4e15fc87c906f0b32151c45781290cc51a5e8918cfe8d1f149c00584bd0d0b130467f4683897a355a2e7c6670b9d19b629084970c99199e25e90290be9198e1a780fa8bf718d437f45c5897a17142fd81cc8c9b14848e18ecd0921190629091c30b4f140c031865d0b4d17ee02e85fb0c4613ec30e92ad09822b44319cc011645188e2608c7e8bf740a42fa85f32052140c283805d0982188c65485fb192a012426f8a63197517ee81484c10bf5188e2f8902900ba149c54b8cef08ba188c64a8a3b171a32ea311d0290bf7140c273852516020c722fac4c119f9096612c87988b8b12f428381cd0b8a173c2fa92550982321c3508c7a8beb149c06485cf0bea17e62608c7a8beb211442d85f1098231fc64384fb0c3a4ab44ec84a50a8e31c40068a6720ed173e2608c848b8b073481485c50be2173c2608ce5135e33fa2e7d0290b9e17ce2608ce48b9f173c2f0c4c119b1173e42287ed09822b0467f45c59cc23914745832f19f916fe3388f828b4f148418e84908a6706240b88cb88a630b64437452d8b462b12244c801063111a606e852e87df00ec44743438ce21242135c73b0ce507360e6826b1999097e0ba805e839b07342448321039a11a41358cc504be0adc03687910fe642f421c834284bf1224135852704be0fbc6468cd30182012413583ef18ee12240e683a5198a0adc1a94489891209ac6634513838e0b6434f4489839a42f423482b309120734135843900da1e443f9834389f6197430e92ad19a2328425286730a8e0634007871b068514162f0875e89df1a6c04c8b62802b00543a144ed802a199a274c0152379139e00a8b2889bf005487844d7802a2942126c01504990a0e00a8282895f005446d4497802a1c2a24ac015205509c600a8270878f00541e34493802a3b0a248c01509dd00ae00a802a891311a40e6826b198e334c0449073198912060e2899888d30fbc1358c7688cb16d48fe867a88830b44906443785a24b5a219c2b5201d0dee00a84ff165213b41bd441d80920d4a20cc5fb1f99073613584ae81fb0db407e85630b35011e158865705be2f4c3b68ed30fda1e7c3d187fd10f2287c76485a724ea1a3c0e68046882f15442e24295852a1e62205c65705ba0ac48fd85a300122f32204d03f200d101e5a88f7c87f3005428190f087ef1c641eb43f58fe214143e18b8087df09ac6668503097a332c01892ae866f0a4419b43ed802a19742818b2909da3b921f5c71b16dd0f9e32b85a307860d2419d43df8dee2e42052c0a51ed90c3e32e85250b4a470c31a830e87770ad41a943b9856a048a1d2d04d0d610df6884899c84bb09745574125805e140c166853b051a4864092437b85ae45d21a8c2d314a9) (ReplayFast.packedGroup 6 0x20043eb857319ca0afc57f800f019a149c255906104ee0a3c143831b0a521a8467f844711a50c6e15f8b0115fe0c5c18d82d908b21d7c291874f06f9214e0a1880e8eeb2ebc0e6475d886e003a3acc35f0352470238ac4ab030e1c540e647438316152a392c1850a951c560c8818d02f6296c6e1444783f2489c22e81c7088e0c52368c7250ba51a3e27f8c448ae315c4886468b85a241ea341d025039919968e4872d0cd915ce260857284a7388c12946338b5227022fcc00f0be7187c38045e18022479a2e7c6610e85171632f8b548ae70334341800e8a7316842e7426f838e38920e5c7470e461d720a6c0cf02ea03e202ec13f03c22ff2007c4c100ba033463c84bd04de12ac02e85c5054212ac02e85c504de0c0c1c680cd18fe2b44638861d09f6131c02492ad094a0ab42b3905f06a6003c1068759190d017625e84c104de072c29c85e103f2017406690bd029a2bc487b861d255a13ec21c8777196a417c25281c50b6a08340089140829b072c13785390bc207e402e8527191e05342758ce08a73072c29c857304de0c0c5e884c1217a2bc466f861d255a13ec21c856720be1294651820d001e467c3ac878b226233822b9c26f06062f4425581cd039613040ef8c8e8a73072c2f04513859646a20e5c4c1056e072c1378303011615cc2f9806d0f161e4475787f31eae071c2898539030e17c4956854725ca172c2ce871b041a138c787905e8af716443a390548a7343dc02484fb1982137c1a98d0a8a2715cc036878b1d5e3d5c0e38eb90f1e3e343c987e1039609bc181808b255a10e42a384eb17521ddc56c8cb119ee08bc170834f09fa222c12241cb898209bc2b985f319fa0adc036878b1d5e3ae416c85f90a2612ac0e6850703964b0c0c3865d0cfe012424688330606010429086990c5e12c429c857b2532214a289c5f90cba01b43c58eaf1d720b6441985270606055c02485071602148428986990c471d4c317863b0962458c65745f980da1e4c3b6902d19fd15ce26085f904de0c0c04585f30a4e188c0fc866500164ab421c8547201601ac3c887f30ae617c42e586330e362c7c82f820c8ae7187427d84a500264ab4181808b1632342c82f852505e2139c2fd85728d0b1a3c60442898a460a24148837c8ccb09bc2f985f90c460c0c045861d255a13ec21c8c9b15ae151c82f8673201645a42f8871b1da1188e181808b095607340ef861d09f6129400792ad0ace10e4181808b19362b5c644877720be0adc117919f031a324c1068793069e1c6c3f0876d10321d641228403193a1dd414b45f984de17e42608623192a073c67f462383f2149c0058c948bf309bc25581cd0982149c181815703be32522f9c5f30da10c461888cfe8be720dc13744fd869e062c07d42a186060e340ef426f897a033427e85f909fa0a8413784c119d909be27e86230be62f54255826f039a13ec956861d0cca151c26081870be245a457b879120be1fcc38a426f8cca4ab42a384390c3a13ec5ea80cd0a0e130457b8bcb20be01ac3c9879110fa1fcc32786450ce609bc317871b0526172c2e484850a521344345875e8ccb13046754623a17a17ce2f984fd89fa188c04482a10d0a13f431180890542199238aca470ce519962608b1f163a033495684fb0c3a417c2b38557041a0a6c86946238bc213f41508623217a1a8428384ab0cca073426084dd19bd199633280730d42130466f8af108724ab427d861d1946155c252919f001a1e4c4008bc90a5e0b6481b864e8ccb130466f8c8f116210e43cc92351945188e2608ce089fb13f4066862289fb13f438a82a1019a141c24688af098201cc0328ad1255a417c291908b0b3a224227ec2a1019a199403980cd115e130456892ad09f618742ab852f055a13f432748af819a13046434715819a130463c42a191420a8438a88af019a130457f826a915f2d743824715854222bc45087150be5234e46681cc8e2b033429380730e2a178415e8f83158e233439980c905ae1062466c5250cba470c18e87b8915f03344508622904b209482a48a180e613aa412c0130bf51c9e60086ca8ccf13fc39d81b11649180e03987048a2701247578833011e144c7ab42a180e613041508ce509d7187427d84a5001e13aa150c2a1098201cc45086028c67197427d861d0b8612942ce800f15d9170e27d861d041a170c250460395e2336427d861d0c664ab2275c65d09f6187410684a1094a1b8400985fb0cd90a8626080cd054231fa175d05525590a8632e82eb13c5085675781c7011e0b640f1c72f09d621ba092d0550b35033606683510982049425e84ab104a033403485c5035e180a092d11b0199048e0d1820e819b199c03484ab0246049495080cc824701a42558125024603340f188b90e4d078e09180cd042a141c26084bd19ca32a48738195054232ea091cf4f019b130425e80cd205233f2066c0690956049425e84c1042a033405b90a102be02dc65482cd03c50336066902900d212ac09284bd098208542938cd919ca1c9c2818a5f01562ee445782bb197632a466c848d07ce1b3c67f40cda05201a4255812500e6012425e84c1042a123466c8ce519522c0428180cd05aa06b4460889905b60abc11783530f3233fc3f68c3120a6461415180cf0c36183c39583bf19761b2c2db8164819b130410a84bd1952)) (q (ReplayFast.packedGroup 6 0x187480e8014809701d411b804b062601a400780c5093212fc026826b012d03160258313217a3454382407580960c4c007807519ba2c3458890b9012d01d625f807500960c4c007865d217a096c68a8e43188238a434590b9007e1c946cb4075897e01d204ecb9517261b2a03ac04b0626003c03a865d217a34547218c411b9a199c85c803f0e86365a03ac56500ea06ac0a18dad068a041c7f088b72042390a025c5bb018a012c04e800f218636045b58b69065102762dd809d018900961688759004a047204ec04b0872003c04e8c3f1c86197429291c30651027625580f10cba14948e1804b001e0ca4236404b809643743c58eaf0872003c04e88991b2d027600784bf012f430c64c404b801e10e402690dd0f1e084c3c587930eda1f8415e80e7091a012c0fc809719f6010c13f8061045e41743b182450db604441d181350f621edc3d9883d1e0e182c7d686af0bfa490406b409781a6003c25f81430cba14948e18439009a43743c582bd012e1a64379863500a2003400c852501ba1d4c3a8837d0d9615ac1ae810a812f013c00680190a4a019417a8097013a13a40a081a9032600fc5be8cbe81a712fc32e85252386003c21c804d21ba1e2c15e80d281ab076412140d3828642bc0f280d9179232fc16c82f302f63f3c1e18477007d01361768c3e809701a406490dd0f1e084c3c987e1057a10e4073800f009a00ec0258cfb04fe0184094801b001a006432e8525238608bc82e82450c0a0d342fd810b0ad6156436585b30ea21a6c04e85ea809700ec86e878b091a086400784bf199e19fc361822f001e12fc58790dd0f261db415e80e700960a8c9688cbe809b149486e87930eda1f8440082bd0cfe003c76d82d9009a33ec117903504fe196482e8245062e1b6c351860b1096220a026c67f001e013425f8b0f199e012c5638cbe80970acc86e87930eda40d432d865909a208bc15181870fc220043c7878b001e2d5c12486090096091418a8317073e3eb43518885100d012e117848d04f209f4025876301aa034c19f404b8002012c19f8549095a123a124d0dd0f221fcc3c987e117863a9c124854f0a9209f435a92668627003c00a8d07001e12fc21c8e86853709fc4478eb50c921e6a00ac0c5001e0c4c743865d041a41cc4f1801500d20a6a189c00f062603160628015001e0e9c6e0919f0f160fe675786c31d710e9e00a90c3018905ce26f85b50cf6059c0e285d1081e19d2062c0150cba003c0b9818d233e1e443f980c51b16019429283a70c9a397a062c01502e6467c3c887f3031a197400783a7018a129c6cb8d73041a168c38d83f8894f00548cf87910fe61e2c0c6865d001e0194292872b0c9a06342468cfb1c02010c253472b8a4a019432e864d04b6197429291c31d5a30fc7218e010c263fe48208d19038e0b4422087390e5645d479086ca818b0e9c0b9800f018a365c11ac4fb09bd03160338015233e1e443f9818d0cba149406282350c9a467c3c78213001e123467d80430f2d08d600781d90cba14948e1877909be13ec11a8e42818b14940338015233e1e443f9878f0426197400780c50e8233ec714804324c91d060c6864d841a422c38d859d07f3277c2e440c5802a01a4064800f0189096e30f861d1c85031632e85252386019c06284df03de0f8480a88550a6e13ec2ae8019001a006c0e2840f1c860bd412d84e8874f00540b9919f0f221fcc3c78f8d0f163ab40c6800f0aa212fc64c83a7197e168c0678ff9175a172407c8ccf07d22ebc01f43a7802a17b430280692006032442a83e1038a103c1d342358b6a1d0494f826520c105ce32e800f172a2e4c6b480650a4a32b425f8dcd09f618741068497094a20942504015801e00540b98e6b1bb2358400792191c9e140c0318c610cba0fe470582350c1e186c187864c846b140c00782350ced05ce00a800f11b61e040b988532052397a11ac2d5046a00fa429c78102e6486445780490a1e003c246888f1d6a1e6c8148cfb0f2f09fc324c21f00c105ce0b9865d001e0fe425f8cbf0b4619242a8850310b620a4800860516de19dc38d82d50b92063c01f4781a432003c6e08db9195a12fc5218dcc802b003c00a8d6120521b3e1898e86802b003c429888b11b6237400a88d50a06003c24688af205233ec7008e5f0086033c13f8c310f0201840968e2914be02ac367803e802b2374007801509cf12fc64c4015801e12fc32e85252386140c2738551161a32fc0bb80cf002a16c43cb8f3711b123760078cad097e40a46e648db801e2cdc64184bf09d6355246cc67710b20b5475691f3007d222e1fc888a91ab40a46cb48af801e40a4721488b80ce19740078d11190614942da908b1fdd214e0079219190612fc8398d548ebb46748b4805e8e2b129c02f45f9835a43922fad0e70b263b8a2b9c895018e476206dc06701b600aa260ca330d31111e021888886370ac472f40cd9b160ac401f400f801e41cc066428185660a02066c4c101990c4623d80c0819b12f40668aff0bf1033626080cd097a33f2066c0cd097a0c44672810f001d0c460078573097a152c255819102f606340c38cef197632a442981cc819b130425e8527019a0c0c0ab8c9503be2c04293830302ae002c18840cd8bea12f42b9875d0e2a130425e875d0ae632546728cfd19de0afc03787930f22) (ReplayFast.packedGroup 6 0x35426c841082bb00546ad8d011cca09fc3c1849b057a01b430287910fe62ebc00a8e8d0192204c703922103de0f8442a815d02e504468198141002a3a346ad803f032234040748e65057a01b43c887f30f261f8413f82d7045e1e0c4f182450c0a3a041a790530cea374c38d849b0b92168c70390af03de076a074c015028240cc6ad8d01189e312c0e78d9d04fa0b2c4f18e8109160f6c01e822f056e01b43c9878b0f1e0d5c3f0876304260b6417282e101d209dc1998311066103a615b822f0f06091403080e9074604443b8427d802a356c6808d9d007e3044160822f0d860d5a13cc6050f0509267df8070848713ec339869d094105063018140846b3cdc3234141828208d400a903319b508d60a080152066130c4508e4082ab18146984141a06605020a9c84f00aa3a546da4141802a092411a8153039e09e42618153046a073c039824304f214940328073002a050413f81551eda233419180c91365096e845859d0b85050632e8e5d09f6096c26f814084f301cc121801519ce0af45638f830aa632f2135c2cb2409096e845820d0b3a0f2a11ac015114208d46a942438be2234a11ac015098632020a9c015048608d400a8153098600540a9807304fa09ac86e4153a1ba1e2c75780731612325c2908155063a0b640a9872e8487005412182499a0622842618e828487005411a8243049206dc2618cbd192e4674285878b1d5e3ab445486828493005411a8243002a01cc12d824904f209f62758d9484f34674135c78b1d5e142c3618ee684b701cc2758cf8849313ac6ff4243856e19742499003018216fc91c4235990222842618d5284331f4c3e887bf1d5e46ca108c0011d61076e2da821916c5075e2f881c9178906ae15d8d4c8327400442f841682af15443774153838e472a0a0c17b1be504ee019835f035204ec8df411d869e185469882110f1d042e6388c8b191e324c1ba8c89045e01c475d83c3240e475a06fc551069e30ec07c40d9845e0f0c15a8889019e1daa045c5b92189012e2a8882300e21e2c3c78f8d1e8d00560258503002a0b348c2806320a61b7c18180590cba1a5a025c015021e012c007801501160b2c4f181528097012c00a865d01160b2c4f1830300b2003c06c8521238604741788c27079a11f4144833081b3003c00a865d01160c14165804b01b2042c3c58eaf0606016404385210b6a3d5c75c81c705b203047fb833506660cdc34c846508d6037c751410ba46e384c8b48e4e81b32ebc045404b802a197404582cb13c60c0c02c800f009614848e1811d05e21694379863b0ea60a24902837c8097012c00a865d01160c1416580870a1e012406c875d0f163abc4198f571d720b640e385210d3218bc258857701820ccc32191750bcd03660078e3521ee382a025c0150cba022c18282cb13c60c0c02c800f01b2047436781410f164674025408b802a0c0c02c800f0116042c0c98b3902ae1974106861d048606ac0eb81db1fe5064e085808b002a0c0c02c82350326090e32e820d0c3a13ec83f92ad038a12940088013228217ec2dc91c520a9064e085800f046a064c0458015023a0bc40f78242846b064c045800f002a0c0c02c865d01b208d408e41938216003c01f808b03261aac8d180710f163abc7ab8eb9038e0b64121c5210b6a1bcc10cc451254d064e007803f0326468c10c8191031610e46ec421980de197400a820d060601643c58eaf1eae3ae40e382d907be06ae30e84fb255a129400880130bf61b8482a870f1c49064e007803f032605043c5806a83270644367410b802a0c0c02c87048117003c00a808b1a5637bc91b878b07f2073c6b9408b8116042c21c8157801e054e6aa84bf1905042e32e800f007e14c45ab40d98a4a470c7b9408b8116003c01f848d01b234fc68e8d610b46111c64140d9811600543f480d90a42070c007803f0cfe468c03887930f161db47578ead02ae054c17886f310f6042a0abc00f091a01244638e130e2a36ca06cc00f007e005484e80d9234601c43c58ead0282054e6d1849f1ad105064198eaf002a197429091c30606016428780491d720b6434c86230de5042e7568303078630ac0a98a5d1322290421f86a70656220451b87f704ce0ba2045c08b0cba13fc24a8065001e00fc0858d3f1a220f0c15a91791f3634d40e4870b118d042e45b865d09fe1254032800f007e05e48d1917900e21e2c085811d89ce365a085c00f1d5e231c2e08cce81b3123469f8d1d1a22025e06783c3045e0ad445f408b8cba13fc24a8065001e00fc0458f9b0376030445d408ba04a005202cc08b02ad012e70084bf197d005600a9219009500a60be8d2a802b003c025801517aa30642d34015812e005421c800f009601640148d15020d01665fc81068053025c007865d0096140c2498015152e12ac02c80630a4212448e180d900522eec18e4029807e117432e85030926018c18783d70786041c1bf838907162c34014829304fe2a12083c65d0c8103c603b89dc80b3140c32e80630a4212448e1802d0f8a016418e40d9801e12fc667404b8096003c6418097002a10e47f740d789fe0db437487370bb5025e025809681a70b54456409789fe003c32e849500c6025a062c3890051025e59b870480eb13fc339834b0ba5013685c826a8097003c0258ce9009a12fc72f404da17a))) (q (q (ReplayFast.packedGroup 6 0x12c68738d7c852b149c02c829509de33fa14ac1f3097213b414a850f1b3600f42fc90e51cea065470284b10a4b0ad4004450fa04a0a56276852700b207cc25c800f09ce38b46cd8e850be2142c28182cd1b3600f4716908d001a21fc0b4850f1c0a168c88e82952111143e846800d0a06312411b801d147639d46e882b5069e14bc35d836d1529141628e84b3214513b6273810f1c8d0a5600382948973149c0079091097112c670285f90e9239d406c8dd083e7149c02c81f3096113a67578a9e8963003c6a98b330b76146c8468483002e015c02a836188e23ba47f9850509da1d820f9c10f0a4e0164837836119de33640c891e10f261db42738cff03e610cc64a43e9a11a161427441f389ce33fc0c891e10f261db416092891602003c67c8b4b23da18f447681f30bc63fb21b0d06f021e149c02c84b106c20fa4060850f0a4a064423890690a61120e5d48471211a16147998ea900ae16642c885b109061d8478b8d1e8a63003c2dd8b5f1b2a35d484685850be2015c2cc89971e2e0712292c00f1cde387c6c681872516071c0e48fb11bf1143e0078e411afa38f470781912516071c0e48fb11bd90fa600783e90a0e41a46ca45078a3642342c284b309d3015c2cc847122c50fa66be8e3d03224a021b0c4b10a12003c837810f0a4e016427481df212239bc0e6836105821e4c3c5876d1cde16ec8a1921f077e37fc0f78492864b0b04117914307d20f8c192824489d3003c8488e408963003c837810f0b76149c02c84b109d200546cd8e851cea142c01e819118223ac43c581c71d5e143c283911d1c0a146c2c284930b6a2652287c00f0a4e00547428487232a1d7c39690271e6618dc5ce44e9801e13a472044b18a4e016425882f1001e0fb460445079c5a40cc0e644ef801e33e4275cb01214513a65f890a31c8d139e29380148983071c7d844b9802a3a12084c5f1025a1bb422c919f0f1e084c3c58eaf007a042403082d9207912c600790911d09103620f82c3081912b63998aae894f35949408ca88327033c2d18171032640045ef81fd1de5125e5478a4d00ee2732249c5b5254d123e0078d5c88ef141c8e3446f8b4605ec2ee919c88db0d3c0c580f488d7363c6d08d710822359a232c00f1d05112e06780092205111e4fc80be8697114c1a5442b8e364832214c03b1d9108460bd82111e0910662858eb08823033c8fd440f9afa268472343f98dee12e21f6c3fb18790f7e5f58b4a879716bc4ff43b38ffe0c521d3c79901210cae3b0844b0ead09e613c901c80ff158427c832b00fe16aa174c51f23da2d2c2c785ff05d2080208ec18b02390e8e79c9127174e0ec407d42e9892e1d5c38882e909210bae32f866105d50e862b692ad0a3e2702182ce4d1cf60d3c6eb41fb8c3a4ab482f86f70c89049e1668f1b0e760c140938b710372054c13e81fa873f0ae465943758a22447208ac2c102290da61fd8c5c86c339bc0c2806a86bb0afc0bc80710f261db45e94355801e3972116c2bf04590d2e17d89d4849706bc281873b05aa233a116ced500d904561a7818b18221e3c7c6878b1d5a3abc3c987e1019e03d407c81150936092c698822d1e010cfe17d8a4e866f01cc199c1b10e390bde2d18b26851f00f41dd425da1c213f20aec511045e195c17382b5203d035616e89d4813f057477880670921013626a8a26802b197406a828f002a187c90c86130622027c032852504ba470c02688710e9614ac17b83331f06218c396866d0ce213bc1f0841886671d2c032865d03ca1ee45b1866485db15fc465409f8cba14847b6809f0e960bb2026c3ed00990cc636d83a0863b1b4c18e42f38c520bca195c5ad0da10ca627f86b88647185c2e2431d82660d5218bd091130d0c4e2888afa83b70eb494b409f9eda035430f82c7210a076c06a89790c3e0a3404f82c7155e3ca40198b5317c638543098015051e0c4439186cb1e2e15642c1859481c303842c5431180e63132187c1cd1c5d0bde17b80bf0566353217bc2b105723512174c6f50e261b2c2a0853f0b2d0a3e06a865d0a3a18e423782f7051e0d141c5897912050a3e28e865d0c7211bc60391c30c3e3fd431f87550d2a0ba414782650b1a30a217bc65d01aa187c557851d0c72488c260828721d10bd610d85d885db348c17642f386c21ce437542efa1fe16241cd42e585ca00fa176cc1d05ee1a6a174c7610e8a3d0a014c029007d0b961728d61031e3472172c19103163762014cf8f00523582126cb1b02c1076e177874d0de505062c285ee820f09341b4867481ab076c0a0801501aa3134083428982a60f6413ec1530702111477f842c82a710ac21483b31dfd050606a851d0c72197423791c302820c0c02c815284e726b403b8a3682bb1c641e9414182ba05020edc0d500e6041a0a0c0630a063f9c28e865d02823fd20e7cceb017e063c6524173805a140c95285930101050631c814104e613020aec0630a063f9c02981418a3a18e460385df097503a6016819b2549035606a8141002a40cc72440d5828240cc06a8015189a1c1206ac141002a40cc6808d5b01d2399415e806d01aa3674088c2bd045e0b6c1ab40d5828240cc07481110a4a019400a8d011ab6399474682bd00da1e443f9827f0cba1e0c30280d502ba3a04845859d048503560c3818d02f638bc6e98e072156) (ReplayFast.packedGroup 6 0x4a2c0e481c71f6237c2084cd43007a3034293805915ce16146f8817b0832071c2f4908d0b321d3c0a390fe80df06240be805e800f001c0848125052a207c0078527002a320414a835b1a0a01bc65e800915ba33c2004c17b0b460022037cadd09f6320467881911a0a16ec03781cd1156187483982b919b649dc3c9876d0eca129425083bf002200d42a381c504724802037c0b103b20ae403787930eda02841d28cda852b40a4293801505290a760078d04852b0a540078d05192e003c27d829d20fe32aa14ed19f0f261db40079073205a336a14ac00f190108463c6916883f731d414e8c7c824b001c08490910249002632b82b9078600244de4125a052149c02c81250a4e005464e8add0a16149c00a8c8719ee005c66981fb198607241089073058233820fdc527002a334c67b8c8709f616ec2da89e90ca20ae493b87930eda41cc670822f055210e495883bf038a490a092d0290249043632b810c824b149c02c8add0872005c09285bb052a1fa429380c10586467c3c887f303f50b0e6448ca1193e195c534429d843231e214ac43915ce16ec0e28125052a467c3c887f30872149c06085bb06ee07ea14acc892562043c65180110335049621c85bb06ee149c06081c5052a31da084c0070212049204fc3d30e2e027a0fdc5bb255a0a742a3852903f504263008108853b10e41bb848084df1bdc81342018a4e016400bc51b211a16142598057002e079c74f41098a4e0164084826f04010a3e2da83e108a239da137c52704b7077c0054201840216ec0ef81cd11562b7414e881f1a9a10e495690731a3607142b38d3d069e20ea100c1df039a22ac8b487910fe6061c956854703f7172c38d81fb0419028632b903522860b641df80a1014e006496941098212003c814907315ba343c69e828f1a9904262938069040207e406085f1030e45a43c887f30f163abc3c9876d0fc2003c21c92ad20e62b7413785470212172c6bf83251b1d08060e6852700b2003c2848201032201ac3c584fb0c3a12940088eaf1ed6487c6b881dd0b6a3004238819684032f5c0078201233e1e2c7578add04b509be0078a9f1acd096e54f8d8e84032e3c3bb8dc4824b0494848826f000e04940078201103e357a100c26f000e049410081cd1156149c02c800f06d2019429191690f221fcc175825a853b05a40c489ed1a9909be092852705e2016434242018a4e054602c81de824b001c814815104de04943bf8201001e18046af4201a0e607e4100852700b24ab430e85670aae121c8ca87231e06431a00bc51b211a1614799800d002e202456d4201801e393462d8c5d0a4e0164956843905d6131c3bb85471bae083415683051cf606348cf822f0e362ddc3c98357026204ac40c82e1101504960a8852700b2121c781875f0e9a1d140928611040204fc8b18e950c761882092c4870ebe1d143a68f031fe6191409f8635024909be00381510a4e0164812800f1b422dd41f441f3858618620a8d0290a4e0164060815103e618040e641f389ce003c0f981090c0210e46eb41f3807a142c0078b411abe13ec21c8d2114c634bc17589e882a3149c02c815103e6344c8b4878f1f1a2dd421c8d6b20e604b46c192ad0eee151c27e8d9283e7149c007826f03e50a562f8899684df016428e84b30c72128c83541f3802a36820a8c0151af5008e2da83c6800f07cc14a802302a2001a126c8170801054628488c919764a842fc8cd9043233ba003c527000e002c14e4007999632542848657049a168c0e4817118721e643df8fe9000e0542126cc95059a0934677800f19f2043c66c826b914a0eea126ccbb0a06068440a88c119b2066e11782e70cae16d433d8165038e0efc4f28c3880470a540f9852700b2066c01142198b46195c17182b50eda00243d1419b83be23242fc80b70a12003c950874921ca15340b4800d03362a7c3cc87ed043204cc8468e6e843337b42198df8833735bc6c68d7d1aca168c15a844a80470a540f9852700b2066c01180ad0b760864041c2cd0a061534041802d037d0866293800b015a153400683ed0671008e293805903e60a540cd80231aea017c8378e1f0267168c2848657153e1e643df880d000e47ca011c52700b207cc14a819b0a1241bc0118133007a08641ba90890f32001c1bd4219877637e2099cb5f059a140c23485bb037e21fc006824c804716ec5b285f10a1209ac01e826f06ea168c0e490890f32086410584090412001c42d81331fd2299c2e384610caa1b5c1f1802284df043c6f6426b8a1235bc6be8d8d0b46487c42c85c70e362aba126c00f211a36520cdc3c504d6066c1268d75051e387a126c5271476066c126826b059a140c01e85f10cae08bc54f82e707761e643ce8c251b861fb43eb852f05563af435d86c501c60efc137424d8be2066c135800f0b76149c5af8d951b1a0b342818a3b031235941a7812d0a5e038c2db85810a8a151c07d8f8d0faa10b20cdc19b021e383a0cdc24d033617c400785bb021e35f47208db7153e1e743eb842d9d7a0dae0e38482849b12c42f88527153e1e743eb90e717e20b342818a3b118214bc6db86bb0d8a3af40e3824c84d7149c33f84b5046e06841648a3b0e662fcc23e842d1dfe0dac8d0826a896b0b2400784b917e23904281801d0a5e3504006858109c612d225cc1a121cd)) (q (ReplayFast.packedGroup 6 0x840e780b10667149c00a833306ab003c5738d04866714240078ae7021e096a0e7c00f0a4e008404d8059039e32f457183e8839f001c04d8021001e02c40fc81cf0666320464b8cf11956043c08a8cda8667149c02c85070041073e04d85270042003c058801524c6320464b8cf113f23412010c09b0042073c57b852700b2003c5968ce6814f140c03185230b9e07bc96c83e12222029a17bc0ab17b1073e04d8527002a33b40078ce700424234848800d007632442b980bf039e031c77183bb19a9073e01085270136001c0078ce7212242340068573017e0054676850919d6122c5738333196e32940e782f68667026c007926319cd0b0e27f87310a5e1c04156866900e9008604d8527002a33b41aa8ceb09fe0ccc0078ce7198e008463d8af700b216a428d85cf0922197c1618c9113f202fc39d88c48587149c04d835519d6003c1618ce686ab026c0078ce706aa40cc67643558136001c63d8333198e061c8b485090f221fcc3c5800f19ce122c28d9091211a161489a8c910076151c59a84d125c90ce68ac8be9249e209a199c3390136149c00a8ced18f62bdc02c800f19ce0d546488333088d0d5604d800f19ce0ce429382c395ee0b0a19cc09b0a4e33ac63d800f19ce2b9c65b817b175e424493181c30186329a192c1b506f23c6a174c5a9035e443a161c05903b10aa616a9202852b458c2ca42918e621b8a137c5010b5e068c401425d8a0206bc7c08a7f0dc216a40318521092a37dc203424388a21122092c499011a0732086c6570b4605f41e192db2205028615b822f20fa01b204dc4c3000d023684680550b0a437c28d84b306c2120a03fc5850135001e03f808d19ca02840188007223233aa050c07f011a02840078ce700ca339457b800719d6149c02c83a081430284046807f19ca001c675800f17ea339a050c07f011a33940038ceb19da3f4c03f808d1922142c63d810d19a90236046807f000e398405083550a4e303402c8b2c814301fc04683552066028403f808d21220d52050c08d00fe001c73080a10a4e01642f940a180fe02346c38e631a8641a471c408da17a023403f8007001e4244733408da052139c092407f814201fc0038cfd011a4584007831719f1055615a8ebe811b01fc050808d001e33e2046c0a100fe149c02c800719fa13ac67f84ff011a01945808154811b31fc64a85090cae0b9c0468a5719b10286003807f014242f4121425b9902325c0868cda8487003c681415f83923afa050c52700b2025203fc527002a01fc003852700b202840af881f015a090c28091ad1dc2207479381cd001e3a147378dcb1c8204b40c0834f042a37fc0d192e88487149c745825b1d05085608e8b8a82bf4244050c07f000e149c02c80a12052028c23240a180fe001c0509161062d028628190290a4e3664745803d059a057c71582151476373c096850b1d1627a432882e7153e1e7c3ce887d0fae409c846862f001a3ec434692a5038e14a405042158a1600f40af8e2b1c0644743cc87ed042a043c7224215a0de380c1718e7282bf02dc0af92a11ce60eec722411d87821eb203fc4e700fd02860b4820880ff001c293805900fe047405041d989fe076208ec2150486003c1f690910e023d2c4e187070c0a372c720854720de04747374243801e2e2210acd570a4e35640ef84ff0016354c59981d980ca055638387010ac60ba2050c07f000e149c02c80a103b205540078e8b1b363a147168fe3251606140bf816d1cea374470285650d1d055683780a1042a36645af8d751b1a06143988aaf1afa1c047a5822f02aa129a10ac0a104ba085412181852501090e8348242842b003c71582151d0509760518e728487295c7074215830a0dac94541d98a4e0164003807f106e0762100c26f024107666cc80a11d16043c8348e448143355c6868d59007a2ccc0878d3b0776115c6a5407f800e149c02c8125040202840ef88b70ac201fc2c8859b0b0605241c182911f890286247800f18aa3a4405081cd20e6131c56e92ad0872392c1568e790a8e375409ec06d025a0972050c657001e02c409e8e4b056e08bc03687930eda0a9416c85131cf20b8c70481d9014108068488125800e180485e812482c707740b14125891e003c6cf8e9120d241cc72541098df20fe204ac61d255a13ec60086450dee18dc82a400789ce001c04a8ce52052001c04a8ce50212003c8488ce6821331ec6488ced0212331c0928cb70392274c53482110d021e648e5412589f6003c6738c910a1227a432882e711460adc8398cd48213003c1008ce6812b04240038355000e042404a90290a4e01640078c131a8a090c03285230b6a003c609852700b20bac84540958212001c1aa9029000e042423b8355001e36246a2803d024a02546f9817b233a106410a878a812b16d480181cd030e02549454125801e35146c48c130a4e01647348125052a090e6f985a302f646743c887f30c3a0bac1214125801e36247348d45039a04948b44295801e42bc6df919f024b13a43c54109a12240cc30080071b0e142c2938e630212049470c80c70be20a540e38fb70f3a1f5c8468ebd001a36f48ec8a3b017e04cc6f842958be23ec46f881c913490496003860102122b9c2938125047338fc2b941259be2398c6c38133017d042630080071b0e350c0848e19030e) (q (ReplayFast.packedGroup 6 0x496046830301aa149c00a84c32122327468582fb05b604940638cd30be22742092c0d50a4e005426183550a4e005406a84c31a1602341818cf72122327428580750a06018c661817d024a32c428d85cf211a161401d8a6305f60f5c66982db0786292c04d89ca824b149c0468303212201d428192630b0a44d40638eed0b3104861e786dc81ab0354090823f00ea035409081250a4e035403a81210c4e04dc18182e9018d049609380208243035403a8527011a0c0c0928137018e09bc03a81250a4e02341818137018e3b8c26186a10a12122c0908cd71972324c66482af02bd04860d88c8b024232d47aa843283630b7440d8ae915ca011c646413787f6076406a412580ea0ba406ac125060601d429380d5212208e208bce3f1129035609281172122149c18180c70d42005417d80d4824332e418c805e822f049403a84c3210216145739027211a18bc01d92610d42142424581170d4214240908ec915a61e7a090cc9319121044645411796262c5c64d8cf5008e330203ac075021701cc05140758a4e0054261810b190e01d46698125060603246859169030e17c43c887d70fe604847bd820b041233dc22f8733095616144fa89f1022e15f4428885710721eec09b85ed082e1b542d0871e82430494181852700ea0054261810b190e334c68591690f163ab475780c9038e229c64e850b11523ec4661410b80ea0484039810b164104862618075043231dc09286a10a12321492a88431d5e12ac0f0908d085231c208ac48924a901d608a8527002a130c03a8b1f00e6048208acbaf0a4e005403a84c31a16321c0928cf724de1e2c7578115193a142c1f7908c822b149c00a84c300ea12ac08a4075844201d40d8873b09fe01cc5d840758442130c03981cf04420494350830300e6149c12180c305021c0403a8669138901d639887012126186c30782ad16763f4403a4243824a1a8428483de84432ebc29381250606086411080c30d42498c57387e903862662110c4c30956078210cc1250d4214245f59026842f1cec72b41d980e607620a2c2f71695049604680bba0de008202bd08d00ae003400c851b09662ecc0ce83cd028a0bba04dc2170b31023604680210176026c086c501034616bc16688c102c245048b2844f0442027a04dc08d017616bc007809b000e149c02c810d19022c2489f85550585043605d808d0a4e0164085c4ff13d2197c28d8067248a0a2c19486f5050502ee273800701360084085808d021a02ec0078219039a32f464b8d05024a33c205dc501001e122c05680bb103a3b84121923f257232f466d8cab00760362121c0ad1dc2140440e80bb001e122c84881cd197a341466d8cab02de0f0c06c82e3019e00ec1fa410d8a4e0054086800f0136086414e8c81192e27e4678421982162c84046416389fe0a42092c16f0786072417e410d80ca003c046810b0136149c02c8523021a06ec8488b091ed10436046852700b21ca2046c0210136149c02c810d011a04940078d030a0a33d40b18c9b1a1608640878cde8433003c1358d0282c7003c10c8d02824b001c04d802102160434046852700b2049416680e90a0617c4007816319e22c24655810f0a5e336c35d82b50e19058e08680070042149c02c806702c504960338124843302b4579408d89ce003c08680670042026c00384990a4e016412182190a4e0164003809b0042019c046800f02c63202046c06709320ccc046829c8667003c0b189f9192d090e086810b03f707bc121849282c71264046410d8216008404d81fb021a330467a83c319a2058c29380831936072417e80151a150bf632b82e718721e643df87ed051f4b6c0a7410d8a4e005404d8021021607ec041800f021a32e46618c8b197a4234087803b077632d212dceaf114a4742086c0070136008408581fb0106003c03181630932149c02c810d04330234678410d8916043400782191a0a32741e1850b039222942044219859a168c2f8848b0a12440c90f82190cae000442c8fe90b8e1e6438d90650cea187c647410d991a334c664805f0a16168c173865720320432041c0ad010507ee085809b03f6149c06081c102c6329a0fdc10b0136001c29380150a46058c00781fb19ea33046428d031a1601ac02983c306de2d5c3c5800505b23f520fdc00f022a14240f08a3f17dd07868488c8082c701bc67a8cd102de3302037c06f0a66332208ad0911a09042e08a81e1021606640ee816308a22d8c2f49173167a163c60a822283c3045404d852700b2003c1008cf0839f1264293820105f9042e08a802122c20454010809b000e149c02c810f0a4e00540ef81cf0a4e00540ef8b3f056a042c100850b053a12f412d41cf98f2323c4fc8ce0822b0454010852700b202dc2a6800d22b20b34293801500ba121c8778f03066a468413684710735045608a809b0042073c1478332822b149c02c809b004200540ef8115190a321c213810f03f5045604d852700b2001c01084bd022a2bf41f48cf0822b149c02c80070042026c0ef801503f20784661829d193a043c9318ce1022a32c20f0c09b000e149c02c8021039e077c25e81e1038614242438a7906d23c0c11282c703ce3aa412d41e182861424243822703ce07841b0925904b50da624390ef22963c0c19a83bd04490d86163848721de3c0c14241cf8136) (ReplayFast.packedGroup 6 0x1c01f43ef800e2cda1f6c0071ac50fa60038e3687c7001c5c943df800e319a1ebc00719050f3e0038d34878f001c69543c5800e31aa1e0c00717b90eee0038b6a8773001c35443a5800e17da1d0c00709890e6e0038e5e86f3001c7364377800e39aa1bac00718310dbe0038d6086d7001c6304369800e33ea1b0c0071d010d6e0038e8686ab001c7144353800e365a1a5c0071b990cfe0038c40866f001c6ed4335800e3762199c00719590cbe0038d1c8633001c5ca4305800e36ca17ec0071b810bde0038e8885df001c68442c3800e3a4a151c0071c390a760038e348523001c7004283800e36aa137c0071ae509ae0038e0c84b7001c6f74247800e2eea121c0071c1508ee0038cbe8473001c703422d800e37d2110c0071d1d08660038dd28417001c6804209800e39220f0c0071ab507660038e8c83af001c73241cf800e31420e6c0071a0d06c60038cce8357001c67441a5800e390a0cdc0071c75064e0038cdc82fb001c709415f800e393a0adc0071b7104de0038d3e8267001c728412f800e3552093c0071a8d04960038b38822f001c6b44115800e3692085c0071af104260038d8081bf001c6d140d5800e2da205dc0071b39026e0038c98812b001c688408d800e362a03ac5a9092101ce2128a64808f062c010c34f01f603d424d80051a61004e2a88192801f10cc95e83b8800f003c0098047004233e48148013008e008467c800720e6336a003c013008e32040108527002a341404480068027004c29380150042003c0238073217a3a12039c013217a00840038013008e01cc007832f0be63902009c021001e011c293801500ea004c8148e8480eb004c010800f008e01d48148e8280eb01d430f801321ce3b8c0178527002a0084003800f008e0c0c04685730bea031c0ca846b1d3a39bc0998dfe811b187c16986a10a12003c45c81cd24aa211c40090290632480c73740758026011c010800720521a84007815b1c81004e03a907300ea149c00a8021000e003c02380131abe149c00a800f1c9a43743c987e1057a09fc62e8073045e091421c82eb034a0c12009c021000e011c00989a1209e3abc42186a10a12003c6ae8d3d24aa09fc0e6925d175e06aa009c021000e1a8400780470026056c6bf40138042001c023800f0d42023403a861d0a1213ec03983030a4e148c95684a5001a004c04a81cd0192137476d823b1c95025603284fb0a46173c350850903ca2ea482a8be70c5e1bfa046c15b1a7901d60238021000e003c2938d5300ea390400a8e850d42142430f8ce3216a0b745f387ff178101d62938015001e0cbc7424047a122011c0468075223600840038527002a33fc3508c9505be0c0c17482fb018e2752046d091008e01d404685270042001c1818ee3018e439c0ca802f0ae600548148021000e325467f8cfd19de32ec285840a811b424402380752052146c29380150042001c64a8cff19b21a8428582af0abe0d4c317803b096d01d6848804700ea41cc01080070a4e005464a8c7f134233fa03ac073008e149c8488015012a00840038c9518fe33fc66c82df21ba096c3c54047808e13ec03992b10c3a4ab400680130ace155c0848ae10e4d011e848804700ea3b8c87385270042001c18180c70b0a026a03ac021000e4244293801500ea0c0c06186a1069501d618184531b36356401e90b723a1011e01080072122011c01080751afa149c00a8e47000e1a8432b8f9d180501d6010800700ea09fc1818527002a114c2818d9b0a1600f48e882af045e04bc3cc87db0fda091c12290350546181432883dd0cee0b5473a407580420cbc00340478a4e0054023840f1a75011e1978d9b1ab2044486e40218a4e00542618075053a042c00784c300ea011c0108c97011a140c05d8cbd003a068440a80110336336a05dc4c3001e01d40108c971a06011c0468a971956075c3ba4021808e01d400784c31a06149c00a835b011a140c16a8a9714be32ac0e688ab017632f40d08815242e336c05684a9004102ee0c185a3111902360238075001e130c6818527002a0d6c640808d0d4213743ba408d8176011e03a800f0986340c293801506b6023467883030d42035464b82df01be011c0e680c724aa3b8c423870319b5011e06f808d0986003c03a80d5192e0b7c02386a1060633c46818527002a065408a8cab031e0cfa08ad0af008d037e04684c3001e01d406a8c9705be1a841818cf11a06149c64080c3057e06441168ed708b209dc08b40d5808e02343508075001e130c6788d030a4e00541ad80d5177204540e640d5808e02343508075001e130c6788d031612149c00a835b00e6320493782bf032213743c9878f039a1f847c690af1616112465585870afe1d3c3a38f370c9e09dc13280df19b5011e04686a100ea003c2618cf1160e2c0c293801506b6122c65e80d5008e325a08bc7610c9e19bc4e240d5801e01d42618cf11a0632f404686a10a4e00541ad80d5022e07349679254822f32f42d1848b1172224466d40d5801e01d42618cf11a0632f46968c8080eb049403a80d51c7e007206ac0d50986149c00a8075024a424466181170c4e04dc09380c6826f035429380150986049458f8336822f03542618527002a01d40928a971962424464e8d0b03ae045c6694125824a0354293801509862c7c03a80731659))))) (q (q (q (ReplayFast.packedGroup 6 0x83428882e720d2204412d82b9027600fa170c1f3050a0834288805f05ce41a4408817d0572103401f41f383e60832142c285041a0b840f9822c85c30a1410690af144a0a8a142c9a10419046601f81c7023109ee2c290df1e2e1662106d1bb041a0a041ac82ef02560d64022833701ba0f141ef82498b0a146c86f90270c6e16442cc856b1e2e1b2c3a7897c841b0d64022820188720cda0f9d051233903ae2a3820d0e3611da05fc32921a9011e32784dd08e23a52022d1bb008e0d6417780bf008a011c0d840bf817e21243c58eaf0a220b9c4cf40bf90921e2c7578533008f011c1ac804501d61e2c75780bf025a0fa482782a2817f02fc02380eb0f163abc09c8ead007a0d6402281f305460de40db8f610a2208b42608fb683e700f4075878f042602fc023878b1d5e04e425f806104ee0d6402280e700d23b2413f83e907be0884099817f0c3e028c846828505a23e8209cc281209e0e6a075c047008a01b442484c2808f011c05f804506aa0a04173851113e63b9a023c04500d2021c060835901ce011c1f486b10c0e05f2023c087008a01a4060835901ce04b4424878b0f1e3abc7c680eb007e011c09c40eb90921e2c7578087008a01a4060835901ce03ac09ccf6b0d6204ca075c3db025a00f4424878f042601843c58f8d02fe122c181827b1fae04e415b80ea8273126c19880fa81d700143c7882b0f261f84075849c817f41cc1248049017e07cc10080bf02720732124c0bf0326080428882e71d8a40b2100c0bf06b20bba05fc359008a00f41009073017e05fc09682e102660de413f824885c30804839841f008a080405f812d20e600f476484610f321e348cf90bd02bd02fe1ac83e9017e0a8a100c2010f321e348cf830300b2011417083f5053a05fc3f1807085c308043cc87ed06b201142b092a905c20fa4816817c85c327cc100c359008a3dac1f4812d09f641cc099848102232b7401f40fd825a11b203fc41708f9011603f80451ed646ec3cc878d23c602e65d7803e80ff46ec1ac804507be03f43c78f8d01722e8c13580cf02220bdc03f82c3040204ae25f822080ff154425f80f700fe0882088c04523760d6405c826b01fa1e2c757878f007a42f41d082c3091a120c75c40b9a3760d6407e878f1f1a1e4c40c83c507be102c05c804503f2039c03484a3255a0bac83990bd0a8e04cc20c82c3045e04440c6835706f20b8456e803f091208341a7812b02621c6c40544a3a3760d6417b8045097e2b9c1104483819e1d9c7568904874308841ef801685030d6417b40fda37600548cf82c324fa478c01f40bf856600f486b8ec8808b0e845d780450a62062c90580bf06b214a205fc3590a9633b2022c045175e0e849058f3f094602fc66a874319ad02fe03482d70502021c33f82fb01ce120c05f818b069e0b9c91d8a3d151603f467544a387422ebc2a084a30a8a145c67844a38742482c2518ce68a8b062c2e64541808a0e8479f84a319b514c61ac8cf68947145c1d04045808a0e849058359094633fa23bc18d18450e86022836920e601141b490bd03260054177923b039904e691d8192808b07e4298830317a204e49058401008a0734087845708ee064a022c18d0aa204e428881f900d61e2c3c78eaf1f1a150425583a1106a1eec0228f528a830634035878b1d5e14c490581390a67448c10545318a6246ec0d54531934204e2294c5171a0904e61ac91bb05dd0116000804501ee04e407c4527807e280487084888a3b0cdc1f382188a270fb400581e08a1f0bbc005820a8a170fa4005830e8a1306340bd82828a0f0ae415a81368a0b0f5c696823a89fb0afc90941e78306079a277c8a7041513b62e6820889d7148c4db44e989ce0da2142c0c90509139e0d2836104fe010c0304035806a00b409744df84b608242d1833a871b1e9c3f6913d01ed0af613f82bd24d61a0418a4285807e071422e89931f5e25da0f9c9b50415079e0b882828233061408c413b86060e340d4847b027607cc11181e705090d661ac801489bb07ac94f44c5819e05ac8f4425f8302097a124c2bd049201821fbcb6707ee1242261c2b3054512f606c803e8973019c2d7849082b316bc03384910ae2056206dc22b01b512de223809080472a5c01144b58f323b22212c171030e0f1a20fd0690335103e0bf8424851b00fc20791e0820f0a3430f8979155e107c7d086ad020e3ca48d844b3834200fa258cfe90f324192254cb9901f5129e56081a489330c0c24c44a393423392250c511010e1d240b985f5055a111c762802889330da485081aa873f05e41cf42ed8b620bb2235c46b09bd09465a1825086fb148c1be44958aa22eb2247cb57007d12261728663007d120e55488b089030b0430a87930f1e1f847c6846d89fa18ac236447da12e064a236c6a508d9008630a90e1004111de01f82c103161c84038446b89ea0052232c45d05760c52230c03d04fe1d6a039c3db03f207240b780730ef6125a22fc7ed0865114e13f817c889f0b9c76284328053403c0cd4007800e00a2184c00706110b9600382e48637001c18d40cd800e0332225c0071f450276003809c888f001c43b442d800e30d2213c0071a3110960038b7e8833001c5d24417800e468a207c0070d65102e0038c68880f001c5864401800e2c421fcc00717790fd60038c62807f) (ReplayFast.packedGroup 6 0xd542458fe9097e017c187908d021e00340ea817c82770b9c288803d011e1e643f68657023200a409d834b091612c414184bf04324234087800d02b6075600e819d886600fa09dc2e70a2200f404787990fda00a432b8503030604b40ce85b50352154409d801d102a068400881a502ca08bc57c41a98fda1e9c07d80f7071a032c00282ab077e0f942598164833b0b9c288803d011e1e6c109812d00c2298c0c187990f4e195c148855101f60e3411e815d821e096a09dc03f0866043c0d24139859a16ec0438399070e0e4c1cb86b70d7e0cfc20083c10602122c01e84b107f203a418c81490aea04b42a88a1c823340a4014c009023204bc4ef800906b20fb400f83d700520f3c09c81e1007a04b408c812f030604ec0e38f570f321e6c3ce87a704261f5c07b80fb00c2081c0028313047a0c3409b8321024d04ee004835907da007c1eb8029079e04e40f08511007a298c1e3812d030604ec07b91310f4904ee2da80cb000a059c1df82e70cae279489141398012046409790270b0a146c014835907da144400f83cf07ae00f453183c70b6a04941f786370af6179208cc02906b200241f68511003e0f3c2a881190f320f5c25f911f1f6e04ec0f041198012046409b80290aa2007c1e7818310b61e9c3df8829092a12741e3860507ae04941f784bf025a078407d8fb1211a0d340f881eb043904660148551003e00241e7818302721e643cd87a71052084c24e815d001204620aed08d07ae00ec0968061048203ea09cc0290aa20d6400483ed0a22007c1e7813903c20f5c88f8fb7027713041e3413980120d6489183ec805300241eb8009065e10e40978029025312fc0f0402981ba002409283ef049100961ac800907da049c82783d6803f00948dd8009003e00a41e38ae70233078425f83d6805300248dd802507ae46ec012801f007a0d6400483ed0a22122c17386571fd2408a012d1bb003e122c01281190a2204a40d5803d09420bf409c822d0b46033c0bb86572206139401f87c70fea1dbc2118ff9053200a209cc1ab15ce12fc0eb41298252232405b801f2376153411d800d211a12fc11c4129a37604a42fc803e825304a42d180b70232007c8dd848b090e2a44950815d02b504a6243801f0aa205dc06785a3016e0464288848b0272089c09480f70f4a1eac7c6877d105a217432890010b9218141f54139803e46ec2a88139007e05dc06785a30232144424581f9038e2f148208bdf0f821f0c7568f8d09a6216407c86530b921b641a783a510ce212c306413982ee033c05b81ad08f6089411481c702521ef208cc01f23760d6408c812b844212fc1774119a3760d640128379016e2caa012d1bb003e122c1ac80250a362b9c08c803d025604e4846800d04d60c0c03180870a06225417d803f07ee0b6c06c82b1078604cc1698a8c827346ec1ac812b004a498c19b412b823200942c2851b003e122c28882df209e1e643cf887d204e18bc82584d10b3a4a143484119804a2b9c8dd801f09160d64177823b0a220dec3cc835923760bbc0128429211900968dd801f06b20094177820b009212d417782df0fda14b411d8195008a439c1568297032500962458025025614448278799097e0864857837b04710096095803d0916413c3cc879b097e0094104846104fe087a012c7ed21ce108c0ca803f17a608e200fc01f09e2007c01283590012046481483ec823340a4004808707de049400b81e10272030c2638add007e288c08c413989f618742528011001241cc09b92ad0ace0fbc00b81e108720cbc09282eb06b216ec09c85b503ba4b340b3803f05ca0db41df834f0276131c15681190ce61fc438d824c8277002409b8087024e0b7c13f89ab05fe272209cc48d001241cc09b8439065e144401e83c702720a6c0934139a0e604dc21c832f15ba12f208cc009058e10cc09b4025803e002481483d6803f009400f800900ff140c097402589ea007e8dd8009025e0a0400f839b06d204e43cc87ed004a129a022c19511821072012c39b0846439c01f81950636109c8c9401f803e0d2c004812f016e1bc40d28025052217e424c803f007a149406c4025832a46ac20e401f86b20024012801f008a04bc84c839a808b00241ac8025003e495c9058d42804b0bdc92b8d58803f050c06e8303215e002400f812f06d200d414881390f321fb45e98895007d007e00490af0a2a495c5988b3318fe34a482787990fda2f4c5608d4b1a7606a41af801f004a173c90e4009a3760024022807f1082073203fc045108201fc004820d13420dda03fc03d008a002410685110606016403f884124c60a7487a824300ae04647d8407f808a002421c807f03b212fc1ad407f808a0c0c02c80dd041a021c27f8565067a45e493985d502d207dc05f853b20d201fa022c04500120cd41f180a280130114004813b05060ccc106819d0f321e348b4830515ce086483484bf02b641cc1a5419d808a0ccc7b5820c8277011400481f306650026142819d0476100410685110cae26840048a69035600fc0d881a908f6050c111813b038e279c0c9419d850a101c20080dd041a144403480870b6a42bc06081b1030e0b9c32b86071146064c15682b9006600fc4f7819d101e07547fb921d131a0ef412841418a360502142c20d050a2894170428583e60a1485783f90286)) (q (ReplayFast.packedGroup 6 0x42bc0a187c504760f5c0bd85050b9a00fc12981928093002404d8015080e004c0ef81ab05de01241b481cd00de082c286804d04762ee422483d70e7a467c2f687930c0a21f432b82dd1ffe1a42026c009002a0bbc0e6804906d2004c037820b0a1a026c20381df0356122c2d1807311720132039c01505de01241b481cd00de082c2868a3f07ad01be00490910135004e004809b002a0bbc0e6804906d206c40378087035601cc11d80cf0026181404591fb055200fa045c0cf0362060c2a883d7233e11bc0ff878f03fa1ea2039c009039a026c00a82ef010e148c0f785b5011600640068167011e01cc281801d013d023e004809b03de005403780e7039a0bbc0d880870116006433d85b502ce06ac0c1844d079a111401f81c50562117416e84968117002404d85b503de148c045916d0bd5022e004809b1616161400a873f0b6a148c03290150192140c248865f1d2e15fc20384010b9e3e1411a4087802a021a037c009013600540e6833300de021e848850e81072a5c041406f801200541778657013606ac03992b7152e08ec037803f0b460f0c1588349067642441054073801206ac0d8809b07ae032415984cf0f261e2c3ca876d1d5a464c76083bf000a0f8411d85a3242a0cec0e384ee809b22440c940498012026c0328401080e148c024856901ba0f24316404980120ccc203809b002a4244024902907ae07340d582ef031a173483981928093077c287403d83ca050c8da40258012045c2a88352803f079c121816b0669003e00491bb01bd00268dd804d00120d6401e83ed001e049c12c8024801f002402483cf024a0d641f683ef003e0dbc398825708ae303c302803f001e0cba024c00901160f1c0e4808703c201241ac83ed0a2208dc117865705ce024c2838073007d022e00f800906de08fc004808703c201241ac83ed0a22113c01f4087803e00241b7812507de021c14584ff017e27a2043c073007e00241ac83ed003e0dbc4208087065d01ce00f800906de04941f78456807b0d64026801f00e60b0c1b583f5011e0b340e6803d012e1e643f680b7152e0cd4814835b091608bc32b82e718620aac06580cf077e090c0d0808b02c902de039801f012e1e643f68359033a0b0a04bc01f00e607341ac8f6b0585023e00f807306ee07341ac801f00e60b0c16f808f053a09fc230904f025a1e7c19a8801152e119401f408f86b2007c03982c3011e0ddc56081190399023e00f8073059a17e43a48bed21ca073401f833506b6065401e848b01b2090a039c0730a06473a039c097037200fc0d181b502d2023c1ac807304d6021c141407386b207240398155019e0cda04bc1b9007e068c0da81af15560c141e0805f165a0c3c2468096811f0b34181805902c5021e074851105ce10cc77387f10476112c3e184c4809b050402680870012007c1b783ef0145021e043803f08462a5c0834087803e0d440e68359003e0b0c17385111dc6439c01e808f0f321fb404380b7032a0ddc5e98242810f0d6400f82c305ce144401e808f0f321fb43df90e702d2021c14e81071476090c0e4814e820f021c77180c706b2439c1698063020d053e1e182e70cae0a3a039c1c9010e0d6417d83c3029e1f0c3ce815d06f2117416d807282bb021c28884b6809b050427b801f00123cfc0268d57190a145c25f8d5c809b1cc40264141a3760502039c2b100e5050600f80270146057a09dc12d01ed04e61578a3c825709fc232404d8c3e01348c1401fa376007a08cc76d0f3e413a074c45f0f3102460d0901a81030ffc1534055825a06a2014c34b073604b4274401f8232015404080e905ce1444043835905f600a400f80c703563b8c4688193158222443f6859d0121020607482e70a2200a400f8087007a031c0478ee30f321fb404081a515820e6a040c51105ce00f4047879f10fa1e643f687a1010e0d6417d801f018e23440148ee30cae140c27285390b3e02040958ac1036d04ae25f82088103195c1738511010e0d6417d84ab0b0a42344e7800d204e15e4040862f107e0ab434888b5087a0a9a074c08706b20bec014801f07d20bdc1bc82db01d2031c1778ee3211a04cc006827f23b226a401f8a9d17c103a61ac812a80ab04641ac813905ee0bbc25f822106b200a4177801f07d20b34846800d021e21fc09981690276132c02a826b01d200fc54b894f066d03a611782b5078648c48bf4055a11a003443f816905de043c0998055078a0c0c02c82cd01d23ec400e833703e200fc0968e95069e43245cf413b807a122c1ac801f07d200a409d814104d603a47d8801d066e071c01f812d0aa23edc1a784a882830724258829f081104ee01e808f0f321e9c3df87ed027609ac565917f066e0f0c54b803e8277140c4f4801d0ca22fec01f413980520b3408c801f06b214441738657027204ec1b481b10916057411d85b501d20ccc048882920021814023c5b50606016484280468123195c17385110f3221e40479123012200ec10581c70a36161425d8c6d028105760e48fe9074d04ee32b82e70a2200a41668119003e00f404787990f7e04ec0748a9703aa0574148842722fd057600f85110cae0b9c01e808f0f3200a416680e903aa1fb454b803f0866122c258815c83ab0d5402f848b1fd104ee1738511007a023c3cc87ed0cae0464014801f0276) (ReplayFast.packedGroup 6 0x71c1cf807c80f730ac15280db052101e61aa801505ee046427e87930eda05740bc92d10d9101de4bd831d138d00d611b835500ee0e6c03d834b006a04bc0bf807880fb1cfc1484035806a01dc1cd801506d20bdc56087ef0fba0abc13f905d0c0a0aa203dc035152e01dc1cd82af006a08dc014854706aa04bc0c6829102da02dc03887910fe601ec409835a80f715940144077a0de00d6014854706aa046401f807707360da4045835b031200d41a7812d021a03ec09787a5015a3ab403d81c7208201f201ac077073604641a5812b025e00d4838407d80fa0a42095c355007e0b0490987930eda005403b839b007e046417b800b05c60d8414885851615022e1b4803f0052151c1aa808b025e0b0490987930eda04341a5803f02561d94140412b877e1bf4213410d858204f2045c07707360d5408c80ad1dc20d2c1b4803f002a043417b8215052101de01480770696022c071c56506b5022e01f808b01c60d540c4818a81c7022c03b834b256e0462066cac105ba3b4c3fe812a811700fc11b8355025e061403cc015016d01de01f83550052151c1b48003869e060415d827f025a01dc07d82450f56000c3c2806080ef04b43ef87e10f561e1c8a6928e805303340978029006a01dc1cd819d0a9901de0d48029802a0334097815500ee00a403c811903de16d418d803f0342072203cc155073600a415781a50c3e01dc066812f0232140c19f8d1500f214bc0fa852321f216c42bf801922da17ba03cc155073600a403b80e3019a04bc15781a50a0604642918065067e345403c849105e6022c86a8abf21f101e63998b7880530d2c1aa8369025a01dc014819d12f600540b882f680530d2c1aa8161007e06041b4812d00ee0334097833f1a2a0e6c01480e313fa25ec03c8a530a5d058600a82f706960d541b4812d00ee033409789e106b605c40b0897a83233f2c7fc4171823200a4070d09101c20e6a0b0c35506d204b403b80cd025e0464056839b0052285c399819080f704647d988a700f50386005836080fb04640f78af31f6601ee1b0800b05ed01de03d807706960d54066812f023200a41cd82c9033a0b1401f8537034a49240c08149069e263c1c081cd1de2109c4eb407b819a04bc0d482cd073501de1aa8369069604b408c8523019a04bc032807707360b240ce803f030225dc03e81cd07ee109c4bf407786aa0da41a5812d019a04bc03d817101c601dc0dc8421130a26041ad85bd130501ee1b4812d055a046429180cd025e01940f785b5039a21548cb816100f60efc00c84910e7e194416c844d054e027c3f7881504264244273402983520464291830306aa0334097836900ca038415681b303de16d40e68855232e058403d83bf0032124439f865121220b6422682a7013e1fbc40a8213005107362da81ef0a4601940d0807d00ee146424841b3835203841a5830306aa03340978369052205c4071816b00ee06e4167842106b60694343827f1362269c2de89b28353033409781a902310386066812f023206cc0f785b501c207264608160836703840b841a9a56e05c40d980e2833b0464056811f819a04ba070c19d02d204642918065019a04bc28185cf002a0bdc181833f1a2a038401f80e30b6a4adc2488f931616294c848831b0cbe047c79b82dd092e47e47bc40e1819a04bc281833f1a2a2a5c399852f080a03845c28760833b0d5422c845d20ae00fa0c8ca1b0b7a2862071c3550522038c066812f03170da41aa803f08ba0a4418184270636005417b865717a60b7476980810ffa1c6c0958341034903c60788a9882e30d5414880e3019a04bc0b88355007e117414883030232148c032836921ce140c0d283f7084e09fc52c8a9d146d05c6066812f067e345416a8503118243e429740e3819a04bc0b481710c620d6a066c11900d206741cd80e306aa0324066816902da215414840e3975e00540c8819d073600fc08c81e50a460cfc68a8179031616d422480b724f611443a3816711ae00640718bc9243a0be41c18b82832306741cd811905b20b7417b819103ca078a0c8c19d07360b7417b82d900d204641aa855d019a07bc0b6829082f30f6c1598291084e150c0bc8fcf0f15062e08c819103160d6c435834a833b06740aac1550232002c8488360833f01ac45e8fea833b046468a81de831b488408c415585ee04641788d150d09033615980710f26200400a8155016e0574066831482bb005416e82f682ab0da413f81a5002a0bdc03887930eda07e403483030192046421b9193077e0f8421340cd8c3e1174295803e80130024066414f80120eea0a0c00903a1049600481d2823300241a94117801209ba08ac009022d042e00481148213002408541078012042206fc00901bd035600480d48177002405d409b8012026a04ac00901290236004808c81d30cbc0cf83c681af08dc8fb80d725aa433c5bc40bf96ae353c1cf40b7834a173417b40a183c20f9c1e340978d7617841b180e48127103c0c1832e81170e641ca8391070a022a047c2bf026d022e5a3837c810f021c1e78ba30609021e04383c702d60cba043cba302da0a0a039c27720c101be004801505f6023408a82dd0cae025406182b3014226e41688108809b09ac00582388093086400a800b066d004e00481cd0136101c00a82ef0026077c0d580490666))) (q (q (ReplayFast.packedGroup 6 0x111c17d8138811702140b98115019e02348fd8000810b000428182cd010a42648c092a1214217e408a8195020e009401f8117069e04740a64085810a140c16680d5029e11a2042c2cd0a0603540a784c700fd000628180df000245841668f1b22ce01fa000c0df010a083c042850300022184223867f022e092c08a808d01362b3c083827f007e0d3c0ba80d705f628d41278a488003031c0848ee1202e0002042cacf020e026c0d181af037206d408b8109007e085408a407f8002042203ec27f025a453409d407b82ee055a03cd1bb012901de15a84c880e7005401f804903f206fc19a82430586439c10a815e8093007c01f8049002613fc10b4049803e00fc024807300261cec03b8441032501de0d5801505de0abc560876d0f26480c16a806d07ad01ce2a3801300e615843028049003e00fc0fc802900ee06ac27983d680ef138c069801280e718142a38049002613fc00f803f0e76026c0328401080e07e4039833300f600a403b83d716e206e416a815304fa01e40b5823b024212e203dc6e50ab501e600989db0022189c5b8819305aa06e40d5801505de026c15782dd00f228f404c8a8080f3026c0328401080e004c1ec86c109ad01de0bf89f680e7151c00984ff0802101c00f803f03f22a5c2b7815907ae00a411d816d13ed0126200801f007e004c2038456803f004c00f8193080e17ca023c3fb039d00d615c82b1024d00be032866a803f004c00f8401080e3d2a00fc02f0356117415d801f06660d3c0c08013024608ec00a83fd05dd00be009801f0a020ccc04d83db03f202b401780350e1207b428f850e806b026c056834f07b608ec22580351f664ae41e8803b1256036201ac44b069e026c03283db03f2143c28f83f713ad00be280823707b64b5448f8e56803f0ccc1a783d70582007c0fc83db006a0a343c988190302100c38d809b008e00bc3b040478026101c0b1403580261164847402f83f20c7c196918b002a143a00fc333069e0604009823707b607e40d580c908ba007c0dd898f06ca264a00fc01f030a0f5a00fc09b005e005400f850e805f0f5c0d580150b9a0bba010c2b70576049a00fc0650a3e014c1fd88a723160a2c2eb81e924462d2c31e82f90606016426b8ff2801304b425f802103c10006014800301be04540008547013612fc05d92e31641000604d8001062e001625f80ba8003026c096809502fe01ac4fb878f0c0a084c7c6813b00022baa001c0290b76006c00f8035022a0094009812d000602548b484bf16ee17b43c780bb069a1814109908d0076018413b82411eca041a001c115030616ec009867f000a041c004808d018e111c0018091007d00262dd8013001200fc16481a1010a003425f908d0175002611785bb002604b40c1834f056a03ec5cf87ad0c0a1f848808244800b16ec0098815000a181439a82c5097e02ec134908c800b16ec009812d030640045cf882f105a20c41a6876d0f561e2409d8005000200bc04680091d8100be01785bb002604b416284bf00c202ec13b8f9f211900d6014801b006a011c02480290aa216ec0098067097e42440e783110412148c05385cf015a075c58580030afe00fc79b82a8809300a400d801f006a011c2dd8013103a205425f804900ab42440eb4049805216ec009803f0aa2060c22e906104ee16d432b82b105ba01541d940478b76004c84884bf043100d600d801f008e16ec02485bb0052024c2dd9091006a01cc0f040358b76424401a8073897e004a024c1c501922152023c04721220122023c5bb0026007c0058029003615440969091039e07842f68b770c0a0d3402389790596149c104401f8052007c00a8221097e16ec009401fa0664244085401b8b7600a400f801b00e601e408a810b206601da03cc079002a0cda03cc0730b76007c84880778aa2168c2dd801315963e3425f885d0ff20882039c01504d5006e2dd80290036045c00984bf212208e200dc5bb0036004a01ac1d7086e13b200dc029097e01cc01a812d15961eb43d287ab0f5e1db43c891691d5a41040e380cf0b76122c32b91f300f600fc00d8077086e137a03bcac120de075a00dc48b003608bc4528762803742444438095020e3ccc006801b059e16c41319134806b00a425f8035022901ce01484bf0aa2009401ad091043100a608c83550052151c01a81a500ee04bc03c836900fa2d3c40a834b052204b487d90910f560d843c2804300e6018203ec07700fd01ee2d1912921f501e600a82f70232038401a81a5002a01dc0978079007e0d54014854706b60b4c1b4818905ee0cfc68a830308ba0c6c28190e702ba195c830852f04ee156429f8315069606fc02a87fe80f300d40d28077025e0b4c03b812f006a06945b881190a0220741cd802f13d628140b4818a80ef00d40d2807705660ae41cd84ad007d01de1aa807702fe0da400a82f70052151c08c80710f261e3c3b68f8d02764ad40658005052216d40f7915b02cd01de03b83612122046203bc34b06aa00a403c8077002a0bdc08c800b05660e6a03cc18701c501de03b807b073501de01a81a500f200fc1af835506d201a4014830301920b444c589bb01fe01da03dc079007e00d425681a480f300d40d2803306aa005417b8119030a01e41cd800b06c2147c02986570572484c3c9878b0eda3ab403d82d90152) (ReplayFast.packedGroup 6 0x98462f826480a711cc24286c71339013e03b9073003a22e400380130a7a00dc01e802b0b0e07945d485230eae1d841958747090a1b2c4ce86c7064500f615080770b5213fc19c873105ea1d8201bc1e51752004c00386bd0dc21b942c387610c9e0a1c46f401d8b0a001a009d2a9117247fc00e8053003201dc01581df007a047c01b8012807b07942da844902ce4b342284037836e04a425f822104720d7405c402b83f22f443bc83df048e0dac68a83ef0622168c24590a4803b47fc0098037000e01dc8ac80b10b0e0bb45e481e51752148c00e84d916c649ec3a3803d00560be201ec1e517524564176801d16c61d1c90e8bc909b207945b187470a4649ec05880771f0a01ec35682d10ce20f4c027401d800e01dc8ac80b10b0e0bb45e481e51752148c032801d007a16d4248927b21aa1cb4179809f009f1d8410d9196807b00ac46f82f908aa1d7a015d21d00ca09b413a823106461b2c39680970dd600ac12a920c800f07945d480770a4645dc2f385e909b216742d985b10e9e0a84003803d009e2f2490e809505f1013e0288294807b01dc0fc8bd1235e004c1ef803700a601f4188926907dd00de03284af211a00dc18884bf1a29001e15081e50a46179c2d8917700ca013c00386bd095e00dc0198574800f00f403b81e522ee0a84027915901662f245da85e90e9e148c2f385b10b66167426c8809234e2ea421b82d90a4600fc00383ed06de0be401a838304ea30a405040078a8e00fc003806b16ae090a035c03f057e01c43c887f30b921c6c90e8672807b07948bb82a1009e4564059801317920b645da85470a46179c2ce91a7046e07e40938377045a05ec035878f0f223e343f9915f0b920e944338805091e0f6c01e82fd019e03dc07c81312525013e21b81e50bd21d3c29191a700ee179c26c807d249a209c05981f9007e013c1ef8bd1048e0d741f7404f83ca45dc29185e709b217a43a7807d009e01442d885b3234e2ea446f9163243a2f940e1826508e901f6028807701562074459407b8b6a065a03bc873002901d62168ba30a120cd2039d1bb03610176055805c80c7056c25f81a501d64ab202eceef0035016e04d907320fe4ab408381150a8e01f2016c5230a421454085809b0a3602ec27184d51a8200b4084805b097e046202dc1cb01aa053c238910b0c3a01747f9402d807e00b403c809b09c613548b487930f1e1f847c684bf0a760464083907f082e03f408a405584820182011c4bf0135007e00f8059003602440118ee1015a0dd419286e68047004400f809100361f1400180150a06020c1bb8379045a0374011819b05a60dd402c852e80470ad41f38054803f0044048801b0f8a000c00a801f00be008c048801b0f8a000c00f805f002200541f48bd30fde1f7455583c1056206d419290e7036205f4181809911864172011c3e905620a741f39091061d007e008801b00060054281801f004609ac066825b05a6091c1fc84688047004400f845d05620c0c814809100361f14014800307b605bc1e1802300c6031454e84151e1201cc13f827300b501ce048801b00060054008813317a61fd4291807502be424426f406380220f0c22e82b100c603c452c40638022000c1ed80910a06018c29183f680b729ec7848a7c8047004400d850305a6133400a8023078a11a2011c3c302de1174158865705ba10ac040401b8022024400d88b900060f6c8738351037d006e00180152052004400d802300e600a41f4805f02fa097c24582e3069e0ad406c87ef1f1a1f7402d81b080e7008c00180150022024403980270266096c06782e902be47ec0ef819a80e70244793802300060054008809100e601dc03d822d061201fc1bb407b8122004400a8003004601cc0a8407780e601640ef837880e70d3c009827f00ee1f647568ed315820b0c24f826a8047006c001801500220c1419b828302b60ad4011821900e60f9c19a407387c606bc422402380220ad400a833700060a0c17187f10f86008c0a280908047000c141801107860244055801521ca45840b483350a3a2efc803401b8022000c81481f907b6006c039801500f6028a001c123205202445dc80290a06148c585802300261614001409988a60a8a03dc247004e0f8c2038aab042a0f7a008d0290022140c0488063003b148c2e740118022007401f82d503722dc454b83cb007e1cec33a803f0e760a2200ec011142a0242008c091003a02bc00884e3243500760488503007e297c54b802900260074001c003097e0762001c029000612fc187401da1220242008c4f7007e024454b8a5f05aa140c03180112406148c24887e70c1e186c302859d0b62027400e836b07ea3cda00ec029000601ea008c091003a068400880d0812b3e148664091808a46ec04540758a06018c192807481170054085408587f6053a03dc07b00bd01fe0c882e2808b46ec016c67f01360214046802d018e0424771810704fe011416a803f05f6111c22e89a9153a2732022c0c70a0605cc76f807e805b02140468001005a041c87385f50846065408a803f0822045a016c085011a000404d827f008a0ab416a803f088e2b043f787f11da61f743e187fd00ee0d341a78115005a050c0d3831521b204141f983dd20ce045a022c08b008a045a045c08502e6045404680010cfe05dc045803f035a)) (q (ReplayFast.packedGroup 6 0xfa013c997004e25da01dd1bb00b100b600c9091006e00a400784bf003200dc00b850b007200d42918221005a002c4b4906f007d00b6016878b1d5a1e4c3b682c70c3e19d438d803b17e600fa01dc019006a489460280be806f402400c402da3de00d200bc303002e01640168327003200dc00bc017003100d600c90090069002e00c81330016082201cc0190006013201bc02d0606016405240358002007c00a80330a260062015c02b003100ce84880188013158427c85d28007006400185af060646ec02c814b001e08fc00f84ff02c644fc3988701221e00fc59e82ad058e151c2b086050cd205a401489fb097203a41e781370a3e0022001c0190002000c83781fa80630064161800b03b100b600c804700161a7c1e2402b808e002c1e24003a376000a013c205132500962758018804700c443a87fb214e2812010c01903de148c000855d14c202a200ec065003346ec00a80192376037c06a80a280330064007802100f216ec00091bb021245a40c3878f04263e3425f811920e613ec21c92ad00b6041c08a8547011a04b456e8488803300648dd80ba80330004007802100f216ec00e91bb018204248b481870f261db40118107021e023417d8447131a0acc8c9806f03820efc00c402380f2000408491690f261db4846800d256200ec06a8023004a015c08b82b7001a4ac408c80790cae40d403789bf05961a244e24025823245a43c78213022a00942f6812d00aa2dda011c079000204248b487930eda00fc1609143007e0efc00c83c3022d0066846801901aa021400085bb0b6a124c0b281f104f60712010c045003b46ec0854017816a0bc443784db1d6d003e8dd8049000201ca003c46b136d00162dd800102d2109473e8092800346ec003800f00f2000404682b300da1e4c3b680c3002a022c17d8447158226e408382d120e600fc08c835d0046045c57380ba8003001c00b81170b6a019c00280d5029e0004175802d2115005e00280070136003c03c800101aa05ec00e8115019e005c05d848d008601041908106803b2f5c002c007001e01e400081190116195c0028117003a26fc286926301750076003800f00f204640008005022e05ec245809b022a033c25f80bb021e4234083803b056e012a002c00701362b9c002400f800e0242000c007001e008403c801d00010086010800f0b52001c00e808d0116443c93e8731033200fc557811712d2041a010c00f0b52001c887927d0332007408b808b06ba00fa00ec00f0b52443c39880f30a69003e003800e8003001c06a800104ba042a009c1130249001e01081f900262f441818389068e0d140038077003a02cc05583df004e0fbc16b85cd08fe1ccc3b44021804207e40098bd106060e2400e82b3016602ac1f7402180260dfc1c5800703f22f441818293071201dc00e82f901660f7c20380bd004d007603b81e50a462dec4594013806607e429181e500ee2ea40038013003a161c150802b0b1e00d401b8f39113a21a41d28a751136221490780ab175e0ee401f802105ae29aa01bc52303ca01dc5d48007002600742c382a10b0a00ac2c78033006a0bb403281f914ee0e944368f0b0072237c5f28a731f8a0a4c1da8a6f0ebe1d842ef86e1006e00fc1f890d5068629b201bc3db0826118c2188a70806b07e41ce8035074a219c44b8037141e00e41d683a911be0a4c5434037875e449c33e86fb07620eac50686cd1406281c5048367142100d650583b114ed00ce0f28ba90a460074015858f0b0e0a8403b81f900660dc41b981250f9e21b41d280350072237a01ac03515720ec4514403587520eac517403383ca2ea4291801d0056163c90780ab0542004c00381f900663ce4449889d113e1f243b988691e160e9401a8037145210d48c3846707b6008416b8a18804300840474037822604940a0842f088610ec21a814b15763c945594035a41e02ac0fc848508fe086c01f90d1006a0b5c54a8a19148a03b40898134806700cc0f28ba90a460074015858f241e02ac2c382a10026001c03b81f9006e2a9c01e8ab908fe00fc01a82d7154500f65178113086a04943e587cd0f6a208409a8039230e039c1ed891f15620f745668ab6806f07945d48523003a161c15080770072237c01b403987060e3c4ce8c1f040500de0fc83a510ca1f2401982a100ee00dc092842f086a0be45524037803a1614015858f00660a8403b811314421d7c7e2874f1f0900ce0f28ba9003a00ac2c785870542001c0fc82d9087e2f2402888df00660dcc08980371e7228bc51583a510da3c2c233830b146100de21f889d113e21a478583a51452119c1858a2c806710fc01987cb0f9e1f3444b87e510da20841d28039006e4a6c1338a2f15720c1c0ed4039912e0a4c1ce8f391572119c1858abc806f2a240808a12806710fc092402b85420bb4009800703ca2ea401584d900ba2ebc077402b8b36051c17681e51752148c73b927b0e8e458c4ce826d04ea08d200ec59900ee07942f4874f0a46179c2d885b30542469c0038ba900ca04fc8b18143028e0144072899d183e3e145da827100723f7432540138a4602cc413801309c22c52009c0b303ca2ea442685231735001e8dd80370026001c00e858f20e614f40f28ba900ee148c45c8587007a15d40158033009e1c8c365921d04660c8c0298be50206) (q (ReplayFast.packedGroup 5 0xdc0cf907305d60af401e40178016264c0268001004201044bb84790291004e00480690002011c0018039053a00b41d2875d10ce1e3c44b8f8d0745004600f802e8017004c0fc91bb005246ec010801b0016002400991bb0092003422e802103f211640268007007206f4013814900220edc4c4898f16b2266a009c00108b2415c00b8009237600b401d829d031e008422d8015003600fc0128047038a401400189970f161e3c02f83a51d5a3e342d180cf20822d8443283dd0f92004c07a403f8042006c1e7403ba37600fa014c01f008d004602791f880132cbc0218b97008611fc39d84ff0012106c7c0400980860f6c008823f00761cec59d84ff080a19e433a85d30012198432f86050a8e00a463289f707dd010e59787310042006c00a84ff00023e0402180030375010e010801b0002011a020c001001625dc0288992807b00840314025804a003201dc021010d00e60108074806f00841a5403580420cda018c021066900be010832e805b0084182402b80420a0a011c0210431007601083e28033008418c4017a3760036006803300ad003602284f1001a000401b400d808a13c400c8041004200e402481f9003e13ec00b804722d21e3c7c692ad0c3a151c25292b5001a012c01a4019a05213c4005803d007600742788017004200e400c8035019e05ac27c8849004626d401840238f1e3e34109878b09e2008401c8049025a123402180611fae427c016401989f200bc278802300321a4c02a4023805613c40fc8003008e466c02c8561004501168dd804480a3014c0284021803e00040198021008e078401880150442016c104861f056642cc3c9876d1d8208ac56f803f17a6001c11c405b8066008400a8221003e07840448030804b0acc1e740078016001a010c0010042012421c84bf005100860108029004a0f3c007805d02fa016c13c405d804241340144025804243b40144021897e003a001c003004900660018020800b001400c405b80060262017c02f0031001e00180070031007600e863280b31cfc00c4057800606da02ac4490031014e1ea801880a3000c3f5404f82360062026c5370031012e80a8018808f000c064404580060e6a020c00306ed00f600183748073000c17e403780060a8a01ac003045900c600181d6805b000c0cd402b83de006200bc003024d002e29180188007000400c80370006005c848850a800700dc01580030016005c135402b801600dc00a802d20e604cc0888015001e00d4965878f1f1a2e2c100400b8032424401680370cfe002c018802b060600ec5b6400b806a00dc33f8039005645a43c9876d005a18940058add05c6) (ReplayFast.packedGroup 2 0x18aa10001000e27a80018012008400080030016003400f836f008e0014003400d80160124001812d0021002e0018001007d000e001800e800f001c0de80168007002400580690002011c0108015000600e40de8017132e0034019899b002604b4018801d003200d401580230b46084425f850d0ffe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33422 : (runProg 6 (evenMask 217) (s33422,get4 s33422 0) p33422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h47 h52 h54 h68 h85 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33422 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,(R Z4914 u112 112),Z790,Z790⟩,⟨Z1525,Z6393,Z1525,Z1525⟩,⟨(R u121 Z2519 121),Z7354,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z296,Z3826,Z296,Z296⟩,⟨(R Z1011 u52 52),Z5341,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1649,(R Z6722 u68 68),Z1649,Z1649⟩,⟨Z2810,Z7733,Z2810,Z2810⟩⟩,⟨⟨Z501,(R Z4108 u120 120),Z501,Z501⟩,⟨(R Z1200 u85 85),(R Z5992 u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1940 101),(R Z6848 u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3105⟩,⟨⟨Z683,(R Z4742 u8 8),Z683,Z683⟩,⟨(R u91 Z1379 91),Z6185,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),Z7087,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z825 u112 112),(R Z4976 u124 124),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1546,Z6486,Z1546,Z1546⟩,⟨(R u116 Z2581 116),Z7435,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z347,Z3866,Z347,Z347⟩,⟨(R u21 Z1060 21),Z5462,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R Z1759 u100 100),(R Z6749 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2869⟩,⟨⟨(R u91 Z554 91),Z4336,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1230,Z6030,Z1230,Z1230⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6915,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R Z3181 u64 64)⟩,⟨⟨Z705,(R Z4770 u8 8),Z705,Z705⟩,⟨(R u27 Z1396 27),Z6234,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2284 37),Z7143,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z898,Z5090,Z898,Z898⟩,⟨(R u27 Z1571 27),Z6540,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2646,Z7522,Z2646,Z2646⟩⟩,⟨⟨(R Z401 u68 68),(R Z3982 u8 8),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1112,Z5894,Z1112,Z1112⟩,⟨(R u36 Z1825 36),(R Z6773 u68 68),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2940 121)⟩,⟨⟨Z603,(R Z4488 u112 112),Z603,Z603⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6096,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2102 121),Z6971,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z721,(R Z4804 u8 8),Z721,Z721⟩,⟨(R u21 Z1449 21),Z6285,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2348,Z7230,Z2348,Z2348⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3749,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z933,(R Z5144 u120 120),Z933,Z933⟩,⟨(R Z1628 u64 64),Z6606,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u118 (R u101 Z2734 101) 118),Z7646,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4016 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1160 21),(R Z5966 u68 68),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1895 101),(R Z6804 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z666,Z4620,Z666,Z666⟩,⟨Z1351,Z6133,Z1351,Z1351⟩,⟨(R u108 Z2154 108),Z7010,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R u111 Z757 111),(R Z4843 u8 8),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1503,Z6326,Z1503,Z1503⟩,⟨(R u111 Z2424 111),Z7296,(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z799 u8 8),Z4926,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1529,Z6452,Z1529,Z1529⟩,⟨Z2561,Z7364,Z2561,Z2561⟩⟩,⟨⟨Z317,Z3832,Z317,Z317⟩,⟨(R u116 Z1022 116),(R (R Z5400 u112 112) u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1653,(R Z6731 u68 68),Z1653,Z1653⟩,⟨Z2816,Z7746,Z2816,Z2816⟩⟩,⟨⟨Z508,Z4144,Z508,Z508⟩,⟨Z1208,(R Z5996 u68 68),Z1208,Z1208⟩,⟨(R u37 Z1961 37),(R Z6861 u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z687,(R Z4752 u8 8),Z687,Z687⟩,⟨(R u91 Z1383 91),Z6194,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),Z7109,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z829 u112 112),(R Z5005 u112 112),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1550,Z6498,Z1550,Z1550⟩,⟨(R u118 Z2585 118),Z7445,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z352,Z3875,Z352,Z352⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5587,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1763,(R Z6754 u68 68),Z1763,Z1763⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z565,Z4416,Z565,Z565⟩,⟨Z1238,Z6042,Z1238,Z1238⟩,⟨(R u36 Z2028 36),Z6922,(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u118 Z3192 118)⟩,⟨⟨Z709,(R Z4785 u8 8),Z709,Z709⟩,⟨(R u27 Z1400 27),Z6245,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7177,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z908 u2 2),Z5102,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u91 Z1585 91),Z6564,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z7531,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R Z405 u68 68),(R Z3988 u8 8),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1135,Z5922,Z1135,Z1135⟩,⟨(R u37 Z1879 37),(R Z6782 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z612 u68 68),Z4508,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6106,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2122,Z6976,Z2122,Z2122⟩,(R u128 Z3241 128)⟩,⟨⟨Z726,(R Z4813 u8 8),Z726,Z726⟩,⟨(R u21 Z1467 21),Z6301,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2354 u38 38),Z7242,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3460⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R u27 Z945 27),Z5210,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1632 u64 64),Z6623,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u118 Z2786 118),Z7658,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z462,(R Z4032 u8 8),Z462,Z462⟩,⟨Z1173,(R Z5971 u68 68),Z1173,Z1173⟩,⟨(R u101 Z1899 101),(R Z6821 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z671,(R Z4680 u120 120),Z671,Z671⟩,⟨Z1356,Z6138,Z1356,Z1356⟩,⟨(R u108 Z2158 108),Z7045,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3323⟩,⟨⟨Z761,(R Z4853 u8 8),Z761,Z761⟩,⟨Z1507,Z6354,Z1507,Z1507⟩,⟨(R (R u111 Z2431 111) u112 112),Z7301,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,Z4935,Z806,Z806⟩,⟨Z1535,Z6458,Z1535,Z1535⟩,⟨(R u116 Z2570 116),Z7402,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3854,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u116 Z1033 116),Z5431,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6736 u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2832,Z7785,Z2832,Z2832⟩⟩,⟨⟨(R u27 Z515 27),(R Z4176 u120 120),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1216,(R Z6000 u68 68),Z1216,Z1216⟩,⟨(R u37 Z1974 37),Z6893,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z691,(R Z4756 u8 8),Z691,Z691⟩,⟨(R u91 Z1388 91),Z6201,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),Z7120,(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z859 65),(R (R Z5051 u120 120) u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z6504,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2606,Z7455,Z2606,Z2606⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u21 Z1097 21),(R (R Z5635 u112 112) u124 124),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1791,(R Z6762 u68 68),Z1791,Z1791⟩,(R u57 Z2927 57)⟩,⟨⟨Z579,Z4436,Z579,Z579⟩,⟨(R Z1249 u120 120),Z6062,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2060 u100 100) u120 120),Z6935,(R (R Z2060 u100 100) u120 120),(R (R Z2060 u100 100) u120 120)⟩,(R u128 (R u118 Z3198 118) 128)⟩,⟨⟨Z713,(R Z4790 u8 8),Z713,Z713⟩,⟨(R u27 Z1404 27),Z6252,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z7193,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,(R Z5120 u112 112),Z922,Z922⟩,⟨(R u91 Z1592 91),Z6572,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,Z7544,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z415 1),(R Z3995 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u118 Z1139 118),(R Z5956 u68 68),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1885 37),(R Z6787 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z640 u5 5),(R Z4540 u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1329,Z6113,Z1329,Z1329⟩,⟨Z2135,Z6986,Z2135,Z2135⟩,(R u111 Z3251 111)⟩,⟨⟨(R Z746 u47 47),(R (R Z4819 u8 8) u112 112),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R Z1494 u85 85),Z6310,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2375,Z7255,Z2375,Z2375⟩,Z3469⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3778,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u91 Z973 91),(R Z5255 u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1641 128),(R Z6713 u68 68),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u118 Z2799 118),Z7689,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨Z475,(R Z4042 u8 8),Z475,Z475⟩,⟨Z1184,(R Z5976 u68 68),Z1184,Z1184⟩,⟨(R u101 Z1932 101),(R Z6830 u68 68),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z675,(R (R Z4712 u120 120) u124 124),Z675,Z675⟩,⟨(R u27 Z1363 27),Z6161,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2162,Z7059,Z2162,Z2162⟩,Z3331⟩,⟨⟨(R u111 Z766 111),(R (R Z4876 u8 8) u112 112),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1511,Z6364,Z1511,Z1511⟩,⟨Z2450,Z7333,Z2450,Z2450⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z815,(R Z4959 u112 112),Z815,Z815⟩,⟨Z1539,Z6464,Z1539,Z1539⟩,⟨Z2577,Z7424,Z2577,Z2577⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R u21 Z1047 21),Z5443,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1712,(R Z6740 u68 68),Z1712,Z1712⟩,(R Z2855 u120 120)⟩,⟨⟨(R u91 Z541 91),Z4308,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1225 u8 8),(R Z6008 u68 68),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1988 101),Z6906,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z701,(R (R Z4764 u8 8) u120 120),Z701,Z701⟩,⟨(R u91 Z1392 91),Z6210,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z7131,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124)⟩,Z3384⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3663,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z885,Z5077,Z885,Z885⟩,⟨(R u27 Z1564 27),Z6526,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2626 116),Z7502,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z394,(R Z3976 u8 8),Z394,Z394⟩,⟨(R u21 Z1103 21),(R (R Z5735 u112 112) u124 124),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1815 u100 100),(R Z6768 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z590 u44 44),(R Z4460 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1253 u120 120),Z6072,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u57 Z2080 57),Z6944,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u118 Z3202 118)⟩,⟨⟨Z717,(R Z4799 u8 8),Z717,Z717⟩,⟨(R u91 Z1425 91),Z6261,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z7207,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3437⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3742,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z929,Z5127,Z929,Z929⟩,⟨Z1606,Z6594,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7637,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4004 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1148,(R Z5961 u68 68),Z1148,Z1148⟩,⟨(R u101 Z1891 101),(R Z6796 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z647,Z4600,Z647,Z647⟩,⟨Z1345,Z6125,Z1345,Z1345⟩,⟨(R u108 Z2147 108),Z6999,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z752,(R Z4827 u8 8),Z752,Z752⟩,⟨(R Z1499 u85 85),Z6317,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2379 u112 112),Z7266,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3488⟩⟩,⟨⟨⟨Z288,Z3820,Z288,Z288⟩,⟨Z990,Z5313,Z990,Z990⟩,⟨(R u128 Z1645 128),(R Z6717 u68 68),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R u118 Z2803 118) u120 120),Z7699,(R (R u118 Z2803 118) u120 120),(R (R u118 Z2803 118) u120 120)⟩⟩,⟨⟨(R Z484 u2 2),Z4052,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R Z1196 u85 85),(R Z5985 u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1936 101),(R Z6839 u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z679,(R Z4735 u8 8),Z679,Z679⟩,⟨(R u27 Z1369 27),Z6173,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2191 u44 44) u47 47),Z7074,(R (R Z2191 u44 44) u47 47),(R (R Z2191 u44 44) u47 47)⟩,Z3341⟩,⟨⟨Z777,(R (R Z4901 u8 8) u124 124),Z777,Z777⟩,⟨Z1519,Z6370,Z1519,Z1519⟩,⟨(R (R Z2461 u44 44) u64 64),Z7343,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z793,Z4921,Z793,Z793⟩,⟨Z1526,Z6394,Z1526,Z1526⟩,⟨Z2537,Z7356,Z2537,Z2537⟩⟩,⟨⟨Z297,Z3828,Z297,Z297⟩,⟨(R Z1014 u52 52),(R Z5348 u120 120),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1650 128),(R Z6723 u68 68),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2811,Z7735,Z2811,Z2811⟩⟩,⟨⟨Z504,Z4128,Z504,Z504⟩,⟨Z1201,(R Z5993 u68 68),Z1201,Z1201⟩,⟨(R u118 (R u101 Z1941 101) 118),(R Z6850 u68 68),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u57 Z3106 57)⟩,⟨⟨Z684,(R (R Z4744 u8 8) u112 112),Z684,Z684⟩,⟨(R u91 Z1380 91),Z6186,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2200 108),Z7093,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z826 u112 112),Z4979,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1547,Z6494,Z1547,Z1547⟩,⟨(R u116 Z2582 116),Z7436,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z348,Z3868,Z348,Z348⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z5491 u112 112) u124 124),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1760 u100 100),(R Z6750 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨(R u91 Z555 91),Z4348,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,Z6034,Z1232,Z1232⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6917,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨Z706,(R Z4772 u8 8),Z706,Z706⟩,⟨(R u27 Z1397 27),Z6236,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),Z7146,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,Z5091,Z901,Z901⟩,⟨(R u27 Z1572 27),Z6546,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2677 116),Z7523,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z402 u68 68),(R Z3983 u8 8),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1132,Z5898,Z1132,Z1132⟩,⟨(R u36 Z1831 36),(R Z6777 u68 68),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u108 Z604 108),Z4492,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6101,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2106 121),Z6972,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z722,(R (R Z4806 u8 8) u112 112),Z722,Z722⟩,⟨(R u21 Z1455 21),Z6286,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2350 u38 38),Z7238,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3446⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3756,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z934,Z5146,Z934,Z934⟩,⟨(R Z1629 u64 64),Z6608,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u101 Z2738 101),Z7650,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4022 u8 8) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1161 21),(R Z5968 u68 68),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1896 101),(R Z6818 u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z668,(R Z4652 u112 112),Z668,Z668⟩,⟨Z1353,Z6134,Z1353,Z1353⟩,⟨(R u108 Z2155 108),Z7014,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3317⟩,⟨⟨Z758,(R Z4844 u8 8),Z758,Z758⟩,⟨Z1504,Z6341,Z1504,Z1504⟩,⟨(R u111 Z2427 111),Z7297,(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3572,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z801 u8 8),(R Z4930 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1530,Z6454,Z1530,Z1530⟩,⟨(R (R Z2562 u52 52) u54 54),Z7371,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3833,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1026,Z5418,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6732 u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2827,Z7757,Z2827,Z2827⟩⟩,⟨⟨Z509,Z4148,Z509,Z509⟩,⟨Z1210,(R Z5997 u68 68),Z1210,Z1210⟩,⟨(R u37 Z1962 37),(R Z6872 u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z688,(R Z4753 u8 8),Z688,Z688⟩,⟨(R u91 Z1384 91),Z6197,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2209 111),Z7110,(R u111 Z2209 111),(R u111 Z2209 111)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z830,(R Z5009 u124 124),Z830,Z830⟩,⟨Z1551,Z6501,Z1551,Z1551⟩,⟨(R u118 Z2586 118),Z7447,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨Z381,Z3876,Z381,Z381⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5591 u112 112),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1765,(R Z6755 u68 68),Z1765,Z1765⟩,(R u57 Z2918 57)⟩,⟨⟨Z567,Z4423,Z567,Z567⟩,⟨Z1239,Z6046,Z1239,Z1239⟩,⟨(R (R Z2035 u8 8) u38 38),Z6924,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u118 Z3193 118)⟩,⟨⟨Z710,(R Z4786 u8 8),Z710,Z710⟩,⟨(R u27 Z1401 27),Z6246,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z7180,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z909 u2 2),Z5103,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u91 Z1586 91),Z6569,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7533,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨Z406,(R Z3990 u8 8),Z406,Z406⟩,⟨(R u118 Z1136 118),Z5930,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u37 Z1880 37),(R Z6783 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6109,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2124,Z6982,Z2124,Z2124⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨Z729,(R Z4814 u8 8),Z729,Z729⟩,⟨Z1470,Z6302,Z1470,Z1470⟩,⟨(R Z2355 u38 38),Z7248,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3463⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3763,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u27 Z954 27),(R Z5215 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1634,Z6624,Z1634,Z1634⟩,⟨(R u118 Z2788 118),Z7661,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z469,(R (R Z4036 u8 8) u120 120),Z469,Z469⟩,⟨Z1180,(R Z5972 u68 68),Z1180,Z1180⟩,⟨(R u101 Z1901 101),(R Z6823 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2998 u124 124)⟩,⟨⟨Z672,(R Z4684 u124 124),Z672,Z672⟩,⟨Z1357,Z6140,Z1357,Z1357⟩,⟨(R u108 Z2159 108),Z7051,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3325⟩,⟨⟨(R u111 Z763 111),(R (R Z4855 u8 8) u120 120),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1508,Z6357,Z1508,Z1508⟩,⟨(R (R u111 Z2432 111) u112 112),Z7305,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,(R Z4945 u112 112),Z809,Z809⟩,⟨Z1536,Z6460,Z1536,Z1536⟩,⟨(R u116 Z2571 116),Z7403,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3858,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1036 u68 68),Z5432,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6737 u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2847,Z7806,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z518 27),(R Z4180 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1219,(R Z6005 u68 68),Z1219,Z1219⟩,⟨(R u101 Z1985 101),Z6899,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z698,(R Z4757 u8 8),Z698,Z698⟩,⟨(R u91 Z1389 91),Z6202,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z7126,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z866 65),Z5059,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z6509,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2616 u52 52),Z7459,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z388,Z3883,Z388,Z388⟩,⟨(R u21 Z1098 21),(R Z5656 u112 112),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1812 u100 100),(R Z6764 u68 68),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 Z2928 57)⟩,⟨⟨Z582,(R Z4444 u112 112),Z582,Z582⟩,⟨(R Z1250 u120 120),Z6064,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R Z2061 u112 112) u120 120),Z6937,(R (R Z2061 u112 112) u120 120),(R (R Z2061 u112 112) u120 120)⟩,(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨Z714,(R (R Z4792 u8 8) u112 112),Z714,Z714⟩,⟨(R u91 Z1421 91),Z6254,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7194,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,Z5121,Z924,Z924⟩,⟨(R u91 Z1596 91),Z6578,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2712 37),Z7633,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3996 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u118 Z1140 118),(R Z5957 u68 68),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6791 u68 68),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z642 u5 5),(R Z4544 u124 124),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1330,Z6114,Z1330,Z1330⟩,⟨(R Z2140 u44 44),Z6992,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u111 Z3257 111)⟩,⟨⟨(R Z749 u47 47),(R Z4820 u8 8),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R Z1495 u85 85),Z6313,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2376 u112 112),Z7257,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3470⟩⟩,⟨⟨⟨Z284,Z3780,Z284,Z284⟩,⟨(R u91 Z979 91),(R Z5265 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1642 128),(R Z6714 u68 68),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R u118 Z2800 118) u120 120),Z7691,(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨Z478,(R Z4044 u8 8),Z478,Z478⟩,⟨Z1193,(R Z5981 u68 68),Z1193,Z1193⟩,⟨(R u101 Z1933 101),(R Z6831 u68 68),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z676,(R Z4716 u120 120),Z676,Z676⟩,⟨(R u27 Z1365 27),Z6162,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2163,Z7060,Z2163,Z2163⟩,Z3337⟩,⟨⟨(R u111 Z768 111),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1512,Z6365,Z1512,Z1512⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7334,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z817,Z4964,Z817,Z817⟩,⟨Z1540,Z6469,Z1540,Z1540⟩,⟨(R u118 (R u116 Z2578 116) 118),Z7425,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨Z335,Z3862,Z335,Z335⟩,⟨(R u21 Z1051 21),(R Z5447 u112 112),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u36 Z1726 36),(R Z6742 u68 68),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u91 Z544 91),Z4320,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1227 u8 8),(R Z6021 u68 68),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u111 (R u101 Z1995 101) 111),Z6908,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,Z3158⟩,⟨⟨Z702,(R (R Z4765 u8 8) u124 124),Z702,Z702⟩,⟨(R u91 Z1393 91),Z6225,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z7135,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124)⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z892,Z5086,Z892,Z892⟩,⟨(R u27 Z1565 27),Z6534,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2627 116),Z7504,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z395,(R Z3978 u8 8),Z395,Z395⟩,⟨Z1106,(R Z5737 u112 112),Z1106,Z1106⟩,⟨Z1817,(R Z6769 u68 68),Z1817,Z1817⟩,(R u121 Z2933 121)⟩,⟨⟨Z592,Z4464,Z592,Z592⟩,⟨Z1254,Z6078,Z1254,Z1254⟩,⟨Z2086,Z6949,Z2086,Z2086⟩,(R u118 Z3204 118)⟩,⟨⟨Z718,(R Z4800 u8 8),Z718,Z718⟩,⟨(R u91 Z1426 91),Z6262,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,Z7227,Z2329,Z2329⟩,Z3439⟩⟩,⟨⟨⟨Z149,Z3743,Z149,Z149⟩,⟨Z930,(R Z5131 u112 112),Z930,Z930⟩,⟨Z1608,Z6595,Z1608,Z1608⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7641,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4006 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1151 21),(R Z5962 u68 68),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1892 101),(R Z6797 u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z648,(R Z4608 u120 120),Z648,Z648⟩,⟨Z1347,Z6126,Z1347,Z1347⟩,⟨Z2148,Z7001,Z2148,Z2148⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z753,(R (R Z4831 u8 8) u112 112),Z753,Z753⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,⟨Z2380,Z7270,Z2380,Z2380⟩,Z3489⟩⟩,⟨⟨⟨Z289,Z3823,Z289,Z289⟩,⟨Z992,Z5315,Z992,Z992⟩,⟨Z1646,(R Z6719 u68 68),Z1646,Z1646⟩,⟨(R u118 Z2804 118),Z7703,(R u118 Z2804 118),(R u118 Z2804 118)⟩⟩,⟨⟨(R Z485 u2 2),Z4072,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R Z1197 u85 85),(R Z5986 u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u118 (R u101 Z1937 101) 118),(R Z6840 u68 68),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z680,(R Z4736 u8 8),Z680,Z680⟩,⟨(R u27 Z1371 27),Z6174,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7080,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3343⟩,⟨⟨Z783,Z4905,Z783,Z783⟩,⟨Z1520,Z6372,Z1520,Z1520⟩,⟨(R u57 Z2490 57),Z7345,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,Z4922,Z796,Z796⟩,⟨Z1527,Z6449,Z1527,Z1527⟩,⟨Z2541,Z7360,Z2541,Z2541⟩⟩,⟨⟨Z298,Z3829,Z298,Z298⟩,⟨Z1016,Z5352,Z1016,Z1016⟩,⟨(R u128 Z1651 128),(R Z6725 u68 68),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2813,Z7739,Z2813,Z2813⟩⟩,⟨⟨Z506,Z4139,Z506,Z506⟩,⟨Z1202,(R Z5994 u68 68),Z1202,Z1202⟩,⟨Z1958,(R Z6854 u68 68),Z1958,Z1958⟩,(R u57 Z3112 57)⟩,⟨⟨Z685,(R Z4749 u8 8),Z685,Z685⟩,⟨(R u91 Z1381 91),Z6189,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 (R u108 Z2201 108) 111),Z7107,(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z827 u112 112),(R Z4995 u112 112),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1548,Z6496,Z1548,Z1548⟩,⟨(R u116 Z2583 116),Z7438,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z349,Z3873,Z349,Z349⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5539 u124 124),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1761 u100 100),(R Z6752 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨(R u91 Z557 91),Z4364,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1233,Z6038,Z1233,Z1233⟩,⟨(R u101 Z2000 101),Z6920,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 Z3187 128)⟩,⟨⟨Z707,(R (R Z4777 u8 8) u112 112),Z707,Z707⟩,⟨(R u27 Z1398 27),Z6237,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z7150,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z904 u2 2),(R Z5095 u112 112),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u91 Z1580 91),Z6561,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),Z7525,(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨Z403,(R Z3984 u8 8),Z403,Z403⟩,⟨Z1133,Z5907,Z1133,Z1133⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z6779 u68 68),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u108 Z607 108),(R Z4500 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6102,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2112,Z6973,Z2112,Z2112⟩,(R u128 Z3239 128)⟩,⟨⟨Z723,(R (R Z4809 u8 8) u120 120),Z723,Z723⟩,⟨(R u21 Z1456 21),Z6293,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2351 u38 38),Z7239,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3447⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3758,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z935,Z5208,Z935,Z935⟩,⟨(R Z1630 u64 64),Z6621,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u101 Z2740 101),Z7652,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z455,(R (R Z4024 u8 8) u112 112),Z455,Z455⟩,⟨(R u21 Z1162 21),(R Z5969 u68 68),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1897 101),(R Z6819 u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z669,(R (R Z4664 u112 112) u124 124),Z669,Z669⟩,⟨Z1354,Z6136,Z1354,Z1354⟩,⟨(R u108 Z2156 108),Z7043,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3319⟩,⟨⟨(R u111 Z759 111),(R Z4847 u8 8),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1505,Z6342,Z1505,Z1505⟩,⟨(R (R u111 Z2429 111) u112 112),Z7298,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z803 u8 8),Z4931,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1533,Z6456,Z1533,Z1533⟩,⟨(R (R Z2563 u52 52) u54 54),Z7375,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3835,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1028 116),Z5419,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6733 u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2829,Z7770,Z2829,Z2829⟩⟩,⟨⟨Z510,Z4156,Z510,Z510⟩,⟨Z1212,(R Z5998 u68 68),Z1212,Z1212⟩,⟨(R u37 Z1970 37),Z6891,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z689,(R Z4754 u8 8),Z689,Z689⟩,⟨(R u91 Z1385 91),Z6198,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2211,Z7118,Z2211,Z2211⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z833 1),(R (R Z5038 u112 112) u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1552,Z6502,Z1552,Z1552⟩,⟨Z2587,Z7451,Z2587,Z2587⟩⟩,⟨⟨Z382,Z3879,Z382,Z382⟩,⟨Z1095,(R Z5601 u112 112),Z1095,Z1095⟩,⟨(R u36 Z1774 36),(R Z6756 u68 68),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R u57 Z2925 57)⟩,⟨⟨Z576,Z4424,Z576,Z576⟩,⟨Z1241,Z6054,Z1241,Z1241⟩,⟨(R (R (R Z2058 u100 100) u112 112) u120 120),Z6926,(R (R (R Z2058 u100 100) u112 112) u120 120),(R (R (R Z2058 u100 100) u112 112) u120 120)⟩,(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨Z711,(R Z4787 u8 8),Z711,Z711⟩,⟨(R u27 Z1402 27),Z6249,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z7182,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3418⟩⟩,⟨⟨⟨Z113,Z3707,Z113,Z113⟩,⟨Z918,Z5104,Z918,Z918⟩,⟨(R u91 Z1590 91),Z6570,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),Z7537,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3992 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u118 Z1137 118),Z5946,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1882 37),(R Z6784 u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z637,(R Z4528 u112 112),Z637,Z637⟩,⟨Z1307,Z6110,Z1307,Z1307⟩,⟨Z2126,Z6983,Z2126,Z2126⟩,(R u128 Z3246 128)⟩,⟨⟨Z738,(R Z4815 u8 8),Z738,Z738⟩,⟨Z1476,Z6305,Z1476,Z1476⟩,⟨Z2362,Z7249,Z2362,Z2362⟩,Z3465⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3764,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z967 91),(R Z5219 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1636 128),Z6665,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u118 Z2796 118),Z7665,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨Z471,(R (R Z4038 u8 8) u124 124),Z471,Z471⟩,⟨Z1182,(R Z5973 u68 68),Z1182,Z1182⟩,⟨(R u101 Z1902 101),(R Z6827 u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z673,Z4692,Z673,Z673⟩,⟨Z1358,Z6145,Z1358,Z1358⟩,⟨Z2160,Z7053,Z2160,Z2160⟩,Z3326⟩,⟨⟨Z764,(R (R Z4856 u8 8) u124 124),Z764,Z764⟩,⟨Z1509,Z6358,Z1509,Z1509⟩,⟨(R (R u111 Z2433 111) u112 112),Z7310,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4953,Z811,Z811⟩,⟨Z1537,Z6461,Z1537,Z1537⟩,⟨(R u118 Z2573 118),Z7405,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,⟨(R u21 Z1044 21),(R Z5436 u112 112),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6738 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2850⟩,⟨⟨(R u27 Z520 27),Z4184,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1222 u8 8),(R Z6006 u68 68),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6901,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u121 Z3144 121)⟩,⟨⟨Z699,(R Z4760 u8 8),Z699,Z699⟩,⟨(R u91 Z1390 91),Z6204,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7128,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z878 u85 85),Z5074,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1559 27),Z6510,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2621 116),Z7462,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z389,Z3885,Z389,Z389⟩,⟨(R u21 Z1100 21),Z5661,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1813 u100 100),(R Z6765 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z588 u44 44),Z4448,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1251 u120 120),Z6066,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R (R Z2062 u100 100) u112 112) u120 120),Z6938,(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R (R Z2062 u100 100) u112 112) u120 120)⟩,(R u128 Z3200 128)⟩,⟨⟨Z715,(R Z4793 u8 8),Z715,Z715⟩,⟨(R u91 Z1422 91),Z6257,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7196,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z926,(R Z5123 u120 120),Z926,Z926⟩,⟨(R u91 Z1597 91),Z6580,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2714 37),Z7634,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4000 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u118 Z1141 118),(R Z5958 u68 68),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1889 101),(R Z6794 u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z643 u5 5),Z4548,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1331,Z6121,Z1331,Z1331⟩,⟨(R u108 Z2144 108),Z6993,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z750 u47 47),(R (R Z4822 u8 8) u120 120),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1496,Z6314,Z1496,Z1496⟩,⟨(R Z2377 u112 112),Z7259,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3471⟩⟩,⟨⟨⟨Z285,Z3782,Z285,Z285⟩,⟨(R u91 Z980 91),(R (R Z5294 u112 112) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1643,(R Z6715 u68 68),Z1643,Z1643⟩,⟨(R (R u118 Z2801 118) u120 120),Z7695,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R Z480 u2 2),(R Z4046 u8 8),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1194,(R Z5982 u68 68),Z1194,Z1194⟩,⟨(R u118 (R u101 Z1934 101) 118),(R Z6833 u68 68),(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z677,(R Z4724 u124 124),Z677,Z677⟩,⟨(R u27 Z1367 27),Z6164,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2168,Z7072,Z2168,Z2168⟩,Z3339⟩,⟨⟨(R u111 Z770 111),(R (R Z4887 u8 8) u112 112),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1513,Z6366,Z1513,Z1513⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7335,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z820,Z4970,Z820,Z820⟩,⟨Z1542,Z6470,Z1542,Z1542⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7426,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨Z343,Z3863,Z343,Z343⟩,⟨(R u21 Z1053 21),Z5452,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z6746 u68 68),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u91 Z546 91),Z4324,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1228,(R Z6022 u68 68),Z1228,Z1228⟩,⟨(R u101 Z1996 101),Z6909,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z703,(R Z4767 u8 8),Z703,Z703⟩,⟨Z1394,Z6226,Z1394,Z1394⟩,⟨Z2276,Z7137,Z2276,Z2276⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3666,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z894,Z5088,Z894,Z894⟩,⟨(R u27 Z1566 27),Z6536,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2630 116),Z7512,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z399,(R Z3979 u8 8),Z399,Z399⟩,⟨Z1107,(R (R (R Z5847 u112 112) u120 120) u124 124),Z1107,Z1107⟩,⟨(R u36 Z1819 36),(R Z6770 u68 68),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u108 Z595 108),Z4472,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6093,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2093 121),Z6950,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3211⟩,⟨⟨Z719,(R Z4801 u8 8),Z719,Z719⟩,⟨(R u91 Z1428 91),Z6264,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z7228,Z2341,Z2341⟩,Z3441⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3745,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z931,(R Z5134 u120 120),Z931,Z931⟩,⟨Z1620,Z6596,Z1620,Z1620⟩,⟨(R u118 (R u101 Z2729 101) 118),Z7643,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4008 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1152 21),(R Z5964 u68 68),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1893 101),(R Z6798 u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z650,(R Z4612 u124 124),Z650,Z650⟩,⟨Z1349,Z6130,Z1349,Z1349⟩,⟨Z2150,Z7003,Z2150,Z2150⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨(R u111 Z754 111),(R Z4838 u8 8),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1501,Z6320,Z1501,Z1501⟩,⟨(R Z2381 u112 112),Z7293,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3491⟩⟩,⟨⟨⟨Z293,Z3824,Z293,Z293⟩,⟨Z1000,Z5316,Z1000,Z1000⟩,⟨(R u128 Z1647 128),(R Z6720 u68 68),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R u118 Z2805 118) u120 120),Z7706,(R (R u118 Z2805 118) u120 120),(R (R u118 Z2805 118) u120 120)⟩⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,⟨(R Z1198 u85 85),(R Z5988 u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1938 101),(R Z6842 u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z681,(R Z4738 u8 8),Z681,Z681⟩,⟨(R u27 Z1377 27),Z6177,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2195 u44 44) u47 47),Z7085,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,Z3347⟩,⟨⟨Z784,Z4906,Z784,Z784⟩,⟨Z1521,Z6377,Z1521,Z1521⟩,⟨(R u57 Z2493 57),Z7347,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z4924,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1528,Z6450,Z1528,Z1528⟩,⟨Z2551,Z7362,Z2551,Z2551⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R u116 Z1019 116),(R Z5370 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1652 128),(R Z6729 u68 68),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2815,Z7742,Z2815,Z2815⟩⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,⟨Z1206,(R Z5995 u68 68),Z1206,Z1206⟩,⟨(R u37 Z1959 37),(R Z6857 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z686,(R Z4751 u8 8),Z686,Z686⟩,⟨(R u91 Z1382 91),Z6190,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z7108,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z828 u112 112),Z5000,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1549,Z6497,Z1549,Z1549⟩,⟨(R u118 Z2584 118),Z7444,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z350,Z3874,Z350,Z350⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5569 u112 112) u124 124),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1762 u100 100),(R Z6753 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2882 u52 52) u54 54)⟩,⟨⟨Z560,Z4372,Z560,Z560⟩,⟨Z1235,Z6040,Z1235,Z1235⟩,⟨Z2011,Z6921,Z2011,Z2011⟩,(R u128 Z3188 128)⟩,⟨⟨Z708,(R Z4784 u8 8),Z708,Z708⟩,⟨(R u27 Z1399 27),Z6238,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),Z7173,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z906 u2 2),(R Z5098 u120 120),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1584 91),Z6562,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7529,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R Z404 u68 68),(R Z3987 u8 8),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u118 Z1134 118),Z5910,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1878 37),(R Z6781 u68 68),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u108 Z610 108),(R Z4504 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6105,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2117,Z6974,Z2117,Z2117⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨Z724,(R (R Z4810 u8 8) u124 124),Z724,Z724⟩,⟨(R u21 Z1461 21),Z6294,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2353 u38 38),Z7240,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3449⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3760,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z941 27),Z5209,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1631 u64 64),Z6622,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u118 Z2784 118),Z7654,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z459,(R Z4028 u8 8),Z459,Z459⟩,⟨(R u21 Z1164 21),(R Z5970 u68 68),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1898 101),(R Z6820 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z670,(R Z4668 u112 112),Z670,Z670⟩,⟨Z1355,Z6137,Z1355,Z1355⟩,⟨(R u108 Z2157 108),Z7044,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3321⟩,⟨⟨(R u111 Z760 111),(R (R Z4852 u8 8) u112 112),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1506,Z6353,Z1506,Z1506⟩,⟨(R (R u111 Z2430 111) u112 112),Z7299,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z805,(R Z4934 u124 124),Z805,Z805⟩,⟨Z1534,Z6457,Z1534,Z1534⟩,⟨(R u118 (R u116 Z2568 116) 118),Z7401,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3841,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u116 Z1030 116),Z5420,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6734 u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2830,Z7774,Z2830,Z2830⟩⟩,⟨⟨Z511,(R Z4164 u112 112),Z511,Z511⟩,⟨Z1214,(R Z5999 u68 68),Z1214,Z1214⟩,⟨(R u37 Z1971 37),Z6892,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z690,(R Z4755 u8 8),Z690,Z690⟩,⟨(R u91 Z1387 91),Z6200,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z7119,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z5039 u112 112) u124 124),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1553,Z6503,Z1553,Z1553⟩,⟨Z2594,Z7453,Z2594,Z2594⟩⟩,⟨⟨Z383,Z3880,Z383,Z383⟩,⟨(R u21 Z1096 21),Z5606,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u36 Z1775 36),(R Z6758 u68 68),(R u36 Z1775 36),(R u36 Z1775 36)⟩,(R u57 Z2926 57)⟩,⟨⟨Z577,Z4428,Z577,Z577⟩,⟨Z1244,Z6058,Z1244,Z1244⟩,⟨(R (R Z2059 u100 100) u112 112),Z6930,(R (R Z2059 u100 100) u112 112),(R (R Z2059 u100 100) u112 112)⟩,(R u128 Z3197 128)⟩,⟨⟨Z712,(R Z4788 u8 8),Z712,Z712⟩,⟨(R u27 Z1403 27),Z6250,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),Z7191,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z920,(R Z5111 u120 120),Z920,Z920⟩,⟨(R u91 Z1591 91),Z6571,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),Z7540,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3994 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1138,(R Z5954 u68 68),Z1138,Z1138⟩,⟨(R u37 Z1883 37),(R Z6785 u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z639 u5 5),Z4532,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1324,Z6112,Z1324,Z1324⟩,⟨Z2134,Z6984,Z2134,Z2134⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z745,(R Z4818 u8 8),Z745,Z745⟩,⟨Z1483,Z6306,Z1483,Z1483⟩,⟨Z2374,Z7251,Z2374,Z2374⟩,Z3467⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3776,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z971 91),(R Z5244 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,Z6666,Z1640,Z1640⟩,⟨(R u118 Z2797 118),Z7688,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z472,(R (R Z4040 u8 8) u124 124),Z472,Z472⟩,⟨Z1183,(R Z5974 u68 68),Z1183,Z1183⟩,⟨(R u101 Z1904 101),(R Z6829 u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z674,Z4704,Z674,Z674⟩,⟨(R u27 Z1362 27),Z6146,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2161,Z7058,Z2161,Z2161⟩,Z3327⟩,⟨⟨(R u111 Z765 111),(R Z4857 u8 8),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1510,Z6362,Z1510,Z1510⟩,⟨(R u111 Z2434 111),Z7312,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z814,Z4957,Z814,Z814⟩,⟨Z1538,Z6462,Z1538,Z1538⟩,⟨(R u118 Z2574 118),Z7423,(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨Z332,Z3860,Z332,Z332⟩,⟨(R u21 Z1046 21),Z5441,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6739 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u27 Z522 27),(R Z4240 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1224 u8 8),(R Z6007 u68 68),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1987 101),Z6902,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z700,(R (R Z4761 u8 8) u112 112),Z700,Z700⟩,⟨(R u91 Z1391 91),Z6209,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z7129,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z5076,Z883,Z883⟩,⟨(R u27 Z1560 27),Z6525,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2623 116),Z7466,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z393,(R Z3974 u8 8),Z393,Z393⟩,⟨(R u21 Z1101 21),(R (R Z5690 u112 112) u124 124),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1814 u100 100),(R Z6767 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z589 u44 44),(R Z4456 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1252 u120 120),Z6070,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R (R Z2063 u100 100) u112 112) u120 120),Z6940,(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R (R Z2063 u100 100) u112 112) u120 120)⟩,(R u118 Z3201 118)⟩,⟨⟨Z716,(R Z4797 u8 8),Z716,Z716⟩,⟨(R u91 Z1423 91),Z6258,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z7205,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z927,(R Z5124 u124 124),Z927,Z927⟩,⟨(R u91 Z1598 91),Z6593,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7635,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z429,(R Z4002 u8 8),Z429,Z429⟩,⟨(R Z1142 u85 85),(R Z5960 u68 68),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1890 101),(R Z6795 u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z644 u5 5),(R Z4596 u112 112),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1344,Z6122,Z1344,Z1344⟩,⟨(R u108 Z2145 108),Z6995,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z751,(R Z4826 u8 8),Z751,Z751⟩,⟨(R Z1498 u85 85),Z6316,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2378 u112 112),Z7263,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3472⟩⟩,⟨⟨⟨Z287,Z3784,Z287,Z287⟩,⟨Z989,(R (R Z5295 u112 112) u124 124),Z989,Z989⟩,⟨Z1644,(R Z6716 u68 68),Z1644,Z1644⟩,⟨(R (R u118 Z2802 118) u120 120),Z7697,(R (R u118 Z2802 118) u120 120),(R (R u118 Z2802 118) u120 120)⟩⟩,⟨⟨(R Z481 u2 2),(R Z4048 u8 8),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R Z1195 u85 85),(R Z5984 u68 68),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1935 101),(R Z6837 u68 68),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z678,(R Z4733 u8 8),Z678,Z678⟩,⟨(R u27 Z1368 27),Z6170,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2170,Z7073,Z2170,Z2170⟩,Z3340⟩,⟨⟨Z771,(R (R Z4899 u8 8) u120 120),Z771,Z771⟩,⟨Z1518,Z6369,Z1518,Z1518⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7337,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z824,(R Z4972 u112 112),Z824,Z824⟩,⟨Z1545,Z6485,Z1545,Z1545⟩,⟨(R u118 (R u116 Z2580 116) 118),Z7434,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨Z346,Z3864,Z346,Z346⟩,⟨(R u21 Z1057 21),(R Z5457 u112 112),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1758,(R Z6748 u68 68),Z1758,Z1758⟩,Z2858⟩,⟨⟨(R u91 Z548 91),Z4328,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1229,(R Z6024 u68 68),Z1229,Z1229⟩,⟨(R u101 Z1997 101),Z6911,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z704,(R Z4769 u8 8),Z704,Z704⟩,⟨(R u27 Z1395 27),Z6233,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2281 37),Z7139,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z896,Z5089,Z896,Z896⟩,⟨(R u27 Z1570 27),Z6538,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,Z7514,Z2632,Z2632⟩⟩,⟨⟨(R Z400 u68 68),(R Z3980 u8 8),(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1109,Z5890,Z1109,Z1109⟩,⟨(R u36 Z1822 36),(R Z6771 u68 68),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u108 Z598 108),Z4480,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6094,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2096 121),Z6951,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3233 u64 64)⟩,⟨⟨Z720,(R Z4802 u8 8),Z720,Z720⟩,⟨Z1447,Z6269,Z1447,Z1447⟩,⟨Z2345,Z7229,Z2345,Z2345⟩,Z3443⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3746,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z932,(R Z5141 u112 112),Z932,Z932⟩,⟨Z1623,Z6605,Z1623,Z1623⟩,⟨(R u118 (R u101 Z2732 101) 118),Z7644,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4014 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,(R Z5965 u68 68),Z1158,Z1158⟩,⟨(R u101 Z1894 101),(R Z6800 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z665,Z4616,Z665,Z665⟩,⟨Z1350,Z6132,Z1350,Z1350⟩,⟨Z2152,Z7007,Z2152,Z2152⟩,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z755,(R (R Z4842 u8 8) u112 112),Z755,Z755⟩,⟨Z1502,Z6325,Z1502,Z1502⟩,⟨(R u111 Z2420 111),Z7295,(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3493⟩⟩,⟨⟨⟨Z295,Z3825,Z295,Z295⟩,⟨Z1001,Z5340,Z1001,Z1001⟩,⟨(R u128 Z1648 128),(R Z6721 u68 68),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2806,Z7710,Z2806,Z2806⟩⟩,⟨⟨Z498,(R Z4096 u112 112),Z498,Z498⟩,⟨Z1199,(R Z5990 u68 68),Z1199,Z1199⟩,⟨(R u118 (R u101 Z1939 101) 118),(R Z6846 u68 68),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z682,(R Z4739 u8 8),Z682,Z682⟩,⟨(R u91 Z1378 91),Z6178,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z7086,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3351⟩,⟨⟨Z787,Z4908,Z787,Z787⟩,⟨Z1524,Z6378,Z1524,Z1524⟩,⟨(R u121 Z2516 121),Z7353,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33422 ok33422)
