import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s43246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 878300895061114926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138001394393243) (lf 139648446742648) (lf 138001394393243) (lf 138001394393243)) (node (lf 1576329144584224798) (lf 5682227753418909384712) (lf 1576329144584224798) (lf 1576329144584224798))) (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 125359359549540) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 630578718045208584) (lf 1581121) (lf 1581121)) (node (lf 16846282987) (lf 7305577262904345001996) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574581174410) (lf 3408249) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3288719375) (lf 864786795630952494) (lf 3288719375) (lf 3288719375)) (node (lf 13490512009) (lf 693632411363393550) (lf 13490512009) (lf 13490512009)) (node (lf 8121131109) (lf 7674539170375017906196) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893331) (lf 86871888125982) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 783720903631814700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229187940496) (lf 1112496871106445348) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980385985) (lf 8781541988576371720240) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 123158390014004) (lf 15235080355) (lf 15235080355)) (node (lf 68723570810925) (lf 774711502937882664) (lf 68723570810925) (lf 68723570810925)) (node (lf 1603345245797105700) (lf 8781289765007005958152) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 110512261111943) (lf 3162451) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824393) (lf 139651063988336) (lf 97318121824393) (lf 97318121824393)) (node (lf 581699) (lf 792708304630841352) (lf 581699) (lf 581699)) (node (lf 69826572574823) (lf 7674638245168773726220) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 936845489248256136) (lf 3408255) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1071961176731410598) (lf 1026926277821235264) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679555) (lf 936826793187762190) (lf 1679555) (lf 1679555)) (node (lf 991351) (lf 8781496937186935144468) (lf 991351) (lf 991351))) (node (node (lf 10330428896601853558792) (lf 15033983132) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516153) (lf 900815593455288366) (lf 516153) (lf 516153)) (node (lf 5704818709) (lf 1112496871911751728) (lf 5704818709) (lf 5704818709)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063587) (lf 1144021520219095098) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557073053) (lf 1008911881190506540) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3277151) (lf 1269899) (lf 1269899)) (node (lf 7181131821) (lf 116558702706772) (lf 7181131821) (lf 7181131821)) (node (lf 8412634141899923931268) (lf 1112503466297262088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144045712428351662) (lf 7305577264003856629774) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 29138736029715) (lf 98965711314996) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681343016) (lf 6346436649659320827928) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027432077) (lf 1112496870032703508) (lf 14027432077) (lf 14027432077)) (node (lf 8255266875) (lf 7231970438291049119770) (lf 8255266875) (lf 8255266875))) (node (node (lf 102815008792731) (lf 963877533244899358) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 954865386053599290) (lf 1564823) (lf 1564823)) (node (lf 14430134423) (lf 936852081955274803) (lf 14430134423) (lf 14430134423)) (lf 3293453))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 109964249989192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 1135002771931398190) (lf 8523358271) (lf 8523358271)) (node (lf 15436906696) (lf 7674728314962298044424) (lf 15436906696) (lf 15436906696))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 864783497096069160) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 882803942651101196) (lf 1646665) (lf 1646665)) (node (lf 2056437) (lf 7231916388498450808846) (lf 2056437) (lf 2056437))) (node (node (lf 99516339626117) (lf 107212853936152) (lf 99516339626117) (lf 99516339626117)) (node (lf 864788446912512144) (lf 810734804814692382) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16040730831) (lf 846775146571595802) (lf 16040730831) (lf 16040730831)) (node (lf 16980598973) (lf 7674692301558441803812) (lf 16980598973) (lf 16980598973))) (node (node (lf 846763051944411276) (lf 1135014319756378152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526453) (lf 1144031963566293078) (lf 12953526453) (lf 12953526453)) (node (lf 123159665246360) (lf 1071964475467087940) (lf 123159665246360) (lf 123159665246360)) (lf 3326229)))) (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 104464276177038) (lf 963877534318641198) (lf 104464276177038) (lf 104464276177038)) (node (lf 1126003273486450842) (lf 7379472335485979164702) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6778806307) (lf 7231754255613330292744) (lf 6778806307) (lf 6778806307))) (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 138553499082876) (lf 1384489) (lf 1384489)) (node (lf 35738222010417) (lf 639585917299965960) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369609389) (lf 7231817308207136849932) (lf 15369609389) (lf 15369609389))) (node (node (lf 114908697059469) (lf 3506553) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228243471) (lf 837768496401563700) (lf 4228243471) (lf 4228243471)) (node (lf 1646789) (lf 792711603165724686) (lf 1646789) (lf 1646789)) (node (lf 8389566549) (lf 7231862348601457147924) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546515) (lf 107213927710764) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 900814493943660588) (lf 103916265447573) (lf 103916265447573)) (node (lf 12470386349580669698066) (lf 936838887815667748) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 139654889996480) (lf 8781532987974186729532) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 107214464286772) (lf 55528088969251) (lf 55528088969251)) (node (lf 11658900736126696718380) (lf 7379481350381815316524) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 15369789605) (lf 6936642379230459625480) (lf 15369789605) (lf 15369789605))) (node (node (lf 92919001325701) (lf 3408215) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121808009) (lf 774702708455473176) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 846775145363636232) (lf 1630403) (lf 1630403)) (node (lf 69826438324327) (lf 7674692288364302270476) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 10470162571) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664227982) (lf 109960827371592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695939) (lf 1071934784022142990) (lf 1695939) (lf 1695939)) (node (lf 2089207) (lf 7674737328758622568468) (lf 2089207) (lf 2089207))) (node (node (lf 101715094446217) (lf 10470121592) (lf 101715094446217) (lf 101715094446217)) (node (lf 516135) (lf 95667981516846) (lf 516135) (lf 516135)) (node (lf 14295916693) (lf 936845484885434416) (lf 14295916693) (lf 14295916693)) (lf 3490055))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 123158390112320) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971885) (lf 963864886311043116) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400238163494748198) (lf 7674584199774221926408) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 17985536013) (lf 3514795) (lf 17985536013) (lf 17985536013)) (node (lf 1342130966965370924) (lf 10470162552) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 56630687899719) (lf 1112519958971924488) (lf 56630687899719) (lf 56630687899719)) (node (lf 1657386792661942320) (lf 6493947546356924235790) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10182836929063844724740) (lf 105562781081664) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318524526761) (lf 6862963498122637312024) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695823) (lf 936830091722645524) (lf 1695823) (lf 1695823)) (node (lf 16980598971) (lf 7305793443383040573466) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043492070650799079562) (lf 1135014319085289502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023575) (lf 102265051349050) (lf 2023575) (lf 2023575)) (node (lf 15101255893) (lf 1071960072789655603) (lf 15101255893) (lf 15101255893)) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 3154452519) (lf 1026937276360065108) (lf 3154452519) (lf 3154452519)) (node (lf 8523341871) (lf 7822284277342989189172) (lf 8523341871) (lf 8523341871)) (node (lf 15436677288) (lf 8781587002582412951560) (lf 15436677288) (lf 15436677288))) (node (node (lf 1216014783430770703) (lf 3441009) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686309) (lf 783720902826508332) (lf 11879686309) (lf 11879686309)) (node (lf 44535120437257) (lf 891789700019830796) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056439) (lf 7231970431693979353102) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957885309074) (lf 878304192119652376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 483379) (lf 1144001177240715294) (lf 483379) (lf 483379)) (node (lf 16040714383) (lf 936833390257528858) (lf 16040714383) (lf 16040714383)) (node (lf 16980549821) (lf 8781532974780047196196) (lf 16980549821) (lf 16980549821))) (node (node (lf 4228112411) (lf 878300894926897196) (lf 4228112411) (lf 4228112411)) (node (lf 12953526425) (lf 138553498763388) (lf 12953526425) (lf 12953526425)) (node (lf 137453652033690) (lf 936857586157355078) (lf 137453652033690) (lf 137453652033690)) (lf 3424537)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 158333969612824) (lf 107214061568046) (lf 158333969612824) (lf 158333969612824)) (node (lf 35738222026797) (lf 8486285987109820284958) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789603) (lf 5460875831733246869512) (lf 15369789603) (lf 15369789603))) (node (node (lf 79791760605869319544422404) (lf 3293515) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 1135032463510175844) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575601) (lf 666607519627640840) (lf 12953575601) (lf 12953575601)) (node (lf 128658162942124) (lf 6936714439023520940044) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 97316510998665) (lf 3375485) (lf 97316510998665) (lf 97316510998665)) (node (lf 91277957943850287122137102) (lf 123157383086132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399305) (lf 846775145766289422) (lf 14027399305) (lf 14027399305)) (node (lf 7852433461) (lf 6936768486617095995412) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642887) (lf 107214464581684) (lf 14429642887) (lf 14429642887)) (node (lf 134702859460757) (lf 1026915283510263852) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698602707) (lf 1071946878650048548) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 7674737355146901635140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 900827140340645946) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472891) (lf 7379508371979579588652) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876165) (lf 8781316786604770230280) (lf 1876165) (lf 1876165))) (node (node (lf 6198790635083801870468) (lf 3178845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342749833) (lf 86871888756766) (lf 11342749833) (lf 11342749833)) (node (lf 55531042054213) (lf 1112496869227397128) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361578709332567638062) (lf 8781532961585907662860) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 82814444134824463330082835) (lf 86871082819614) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695688749) (lf 125353990160484) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794243) (lf 806234503185203220) (lf 1794243) (lf 1794243)) (node (lf 1693419988264583224) (lf 7305649328194964455450) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 828746454143238280) (lf 139651064234110) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564857) (lf 837768497206870068) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 1071955129416925232) (lf 16443416725) (lf 16443416725)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 125906229469349) (lf 107215269593152) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401697948) (lf 837765195719196718) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040911015) (lf 7305703361494888349704) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703013) (lf 783713206245113886) (lf 3288703013) (lf 3288703013)) (node (lf 98531217785703672605851654) (lf 1112473779751305228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007715) (lf 8781343811501069385742) (lf 1007715) (lf 1007715))) (node (node (lf 10182981059645284720644) (lf 15033565323) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 106114751783057) (lf 774702706844860440) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465167) (lf 1071938082557026324) (lf 5436465167) (lf 5436465167)) (node (lf 16846119099) (lf 8781541976481743814682) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 878304193193394216) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639449) (lf 105563586166848) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 891820490371940420) (lf 14430052505) (lf 14430052505)) (lf 3391763))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 6912598055) (lf 1135023667417153620) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 1008916279773954100) (lf 12953575583) (lf 12953575583)) (node (lf 8255299691) (lf 6936615359831718608908) (lf 8255299691) (lf 8255299691))) (node (node (lf 113809185431687) (lf 3359091) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915460010125) (lf 900814493138354220) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512069) (lf 936825696293617676) (lf 13490512069) (lf 13490512069)) (node (lf 2056403) (lf 7305793436785970806798) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 963877532842246168) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 864783497901375528) (lf 1532083) (lf 1532083)) (node (lf 184725470322766) (lf 806241101328810020) (lf 184725470322766) (lf 184725470322766)) (node (lf 14093884496544902529086) (lf 7231970450385677025328) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 253967) (lf 900827139401121836) (lf 253967) (lf 253967)) (node (lf 4228358203) (lf 1135032460892930148) (lf 4228358203) (lf 4228358203)) (node (lf 2850940) (lf 1071965574978715718) (lf 2850940) (lf 2850940)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 878304193998700596) (lf 303139) (lf 303139)) (node (lf 68723570860077) (lf 6420241649148895789096) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 6936615357632695353352) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3244369) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920724719606218145800) (lf 1135033563021803622) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953526449) (lf 738665109102297096) (lf 12953526449) (lf 12953526449)) (node (lf 1957999) (lf 8781388846397831544844) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 3473789) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221903) (lf 1026922979286351930) (lf 131403519221903) (lf 131403519221903)) (node (lf 876623) (lf 1112496869630050318) (lf 876623) (lf 876623)) (node (lf 16443547861) (lf 8781442893991406600212) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910025) (lf 109964250284104) (lf 1677910025) (lf 1677910025)) (node (lf 9002857885867424759956) (lf 1135001674567352364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 846773494955343920) (lf 1744981) (lf 1744981)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 1035935129162006586) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100906021037) (lf 7084387488397454164012) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369543845) (lf 7231817306008113594376) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 3293533) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416524425) (lf 98966516662324) (lf 12416524425) (lf 12416524425)) (node (lf 11953940559313576148996) (lf 1112497968739041288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1144045712696983758) (lf 6051198666989325418510) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403111059) (lf 107213927612460) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 810733705034629144) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925259) (lf 806241100255068180) (lf 1925259) (lf 1925259)) (node (lf 8389615723) (lf 7231916395095520575514) (lf 8389615723) (lf 8389615723))) (node (node (lf 155035032076315) (lf 878300893987373086) (lf 155035032076315) (lf 155035032076315)) (node (lf 1564851) (lf 98966516400180) (lf 1564851) (lf 1564851)) (node (lf 5839151175) (lf 1112496872717058108) (lf 5839151175) (lf 5839151175)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3326269) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 123158725681224) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 8486403089496225153070) (lf 1564735) (lf 1564735)) (node (lf 15504023753) (lf 7305757404690416893960) (lf 15504023753) (lf 15504023753))) (node (node (lf 7526974222789667537028) (lf 3408231) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3020201997) (lf 123155906691102) (lf 3020201997) (lf 3020201997)) (node (lf 7896134315035445444742) (lf 1112479277309526028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811059) (lf 7305649321597894688782) (lf 811059) (lf 811059))) (node (node (lf 99516339658901) (lf 13087408240) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751733905) (lf 7379508360984463310872) (lf 106114751733905) (lf 106114751733905)) (node (lf 909391) (lf 806234503587856410) (lf 909391) (lf 909391)) (node (lf 8389566525) (lf 7674638258362913259556) (lf 8389566525) (lf 8389566525))) (node (node (lf 846763051944411276) (lf 1026927928699289640) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8120705081) (lf 1026937273742819412) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 936856486645727300) (lf 15101141145) (lf 15101141145)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 117660831318102) (lf 11342766215) (lf 11342766215)) (node (lf 17114325179) (lf 123158725001288) (lf 17114325179) (lf 17114325179)) (node (lf 1958123) (lf 8781289767206029213708) (lf 1958123) (lf 1958123))) (node (node (lf 113811198828687) (lf 3506547) (lf 113811198828687) (lf 113811198828687)) (node (lf 846773498580074636) (lf 94567664582700) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399367) (lf 1071933685114978316) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 8781541969884674048014) (lf 1728691) (lf 1728691))) (node (node (lf 2080563219) (lf 107212585173016) (lf 2080563219) (lf 2080563219)) (node (lf 33538930286629) (lf 92369446633512) (lf 33538930286629) (lf 33538930286629)) (node (lf 8265082710607389065360) (lf 1112492473059868708) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1148555360443678910) (lf 7305793455477668479024) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2080563215) (lf 94565516730412) (lf 2080563215) (lf 2080563215)) (node (lf 4228341787) (lf 10469965936) (lf 4228341787) (lf 4228341787)) (node (lf 192422991282254) (lf 1071971072536854608) (lf 192422991282254) (lf 192422991282254)) (lf 3326235))))) (node (node (node (node (node (lf 155653) (lf 3293473) (lf 155653) (lf 155653)) (node (lf 87421510402190) (lf 878304193596047406) (lf 87421510402190) (lf 87421510402190)) (node (lf 855787295844221082) (lf 1144052854287220860) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843409) (lf 6051162634893771505672) (lf 1843409) (lf 1843409))) (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 126458871177318) (lf 15503581351) (lf 15503581351)) (node (lf 35738356260913) (lf 806221308240166920) (lf 35738356260913) (lf 35738356260913)) (node (lf 15772459181) (lf 7674512144379207122956) (lf 15772459181) (lf 15772459181))) (node (node (lf 7600842271574514024582) (lf 3424633) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7449485359) (lf 900815592649981998) (lf 7449485359) (lf 7449485359)) (node (lf 14027399365) (lf 806229005224329230) (lf 14027399365) (lf 14027399365)) (node (lf 8121131093) (lf 8781343814799604269076) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671562903) (lf 107212988186654) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 810742501396086828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 891802890870874148) (lf 1728595) (lf 1728595)) (node (lf 17047716064) (lf 8781587024572645507120) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 1017911383462019235) (lf 1026927929504596020) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11658630518499585720364) (lf 1008922876038512680) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1603345245796859940) (lf 5682263782215928414216) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 84122371432581) (lf 3342675) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879653543) (lf 138551552344184) (lf 11879653543) (lf 11879653543)) (node (lf 680003) (lf 806241099449761800) (lf 680003) (lf 680003)) (node (lf 62129856897071) (lf 8781442889593360089100) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 936845489248239752) (lf 3441023) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1071953480082833550) (lf 105562780860480) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794253) (lf 936847138313863182) (lf 1794253) (lf 1794253)) (node (lf 1040503) (lf 7305793440084505690132) (lf 1040503) (lf 1040503))) (node (node (lf 84122774184073) (lf 125357413072996) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 963865988238589998) (lf 516147) (lf 516147)) (node (lf 7852433429) (lf 891809487940640816) (lf 7852433429) (lf 7852433429)) (lf 3358983))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 900827140743299136) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472877) (lf 9298023798844391161900) (lf 139101174472877) (lf 139101174472877)) (node (lf 61029808365639) (lf 6936714436824497684488) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 3293535) (lf 1155085) (lf 1155085)) (node (lf 7181131823) (lf 117658214334550) (lf 7181131823) (lf 7181131823)) (node (lf 8412670170696942895236) (lf 1071931485487259656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856716849) (lf 7674512145478718750734) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46730922074131) (lf 107214464483380) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124826914795126824) (lf 7084306412609045069848) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1679557) (lf 891794094777851924) (lf 1679557) (lf 1679557)) (node (lf 17114833147) (lf 7305757414586021543962) (lf 17114833147) (lf 17114833147))) (node (node (lf 120407194837147) (lf 123158389833758) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023615) (lf 123157785837626) (lf 2023615) (lf 2023615)) (node (lf 14430036119) (lf 936852088599216188) (lf 14430036119) (lf 14430036119)) (lf 3326221))) (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855876) (lf 1135017070347386952) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 15436906664) (lf 8781532959386884407304) (lf 15436906664) (lf 15436906664))) (node (node (lf 1215997190170861574) (lf 3309935) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 33538124849165) (lf 900812294115098664) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453701) (lf 1112496869495832588) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 7305703364793423233038) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 878288798956634136) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446778294416) (lf 837756402578964510) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027448463) (lf 882803943590625306) (lf 14027448463) (lf 14027448463)) (node (lf 2072821) (lf 8781496945983028166692) (lf 2072821) (lf 2072821))) (node (node (lf 103364630315148) (lf 1144021519011135528) (lf 103364630315148) (lf 103364630315148)) (node (lf 12416622761) (lf 125359359230052) (lf 12416622761) (lf 12416622761)) (node (lf 123159531028632) (lf 1071964471440556100) (lf 123159531028632) (lf 123159531028632)) (lf 3227927)))) (node (node (node (node (lf 286727) (lf 3227941) (lf 286727) (lf 286727)) (node (lf 4362330137) (lf 123158389964846) (lf 4362330137) (lf 4362330137)) (node (lf 1126004372998078618) (lf 1008900885134540830) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 7305541231908302716936) (lf 7181492323) (lf 7181492323))) (node (node (lf 9740061028098481635332) (lf 3195211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 139653010710654) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575921) (lf 806222407751811080) (lf 4362575921) (lf 4362575921)) (node (lf 16980222125) (lf 7305604284502109274124) (lf 16980222125) (lf 16980222125))) (node (node (lf 97316511015049) (lf 3539321) (lf 97316511015049) (lf 97316511015049)) (node (lf 7449600047) (lf 864790094165835828) (lf 7449600047) (lf 7449600047)) (node (lf 13490495625) (lf 806241099852414990) (lf 13490495625) (lf 13490495625)) (node (lf 8389566517) (lf 7305649324896429572116) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 95667981738030) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 954857689472204844) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 936847139790258212) (lf 14430150867) (lf 14430150867)) (node (lf 17047486656) (lf 7674737350748855124028) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 1597603) (lf 3359023) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 1135014320561684532) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187765) (lf 783720900679024684) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789637) (lf 7231790284410349322248) (lf 15369789637) (lf 15369789637))) (node (node (lf 92919001391241) (lf 3424599) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653541) (lf 783709907710230552) (lf 11879653541) (lf 11879653541)) (node (lf 1728707) (lf 882780298319126536) (lf 1728707) (lf 1728707)) (node (lf 69826438324271) (lf 8781496932788888633356) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5570207763) (lf 10470162499) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 123159530569812) (lf 1450033) (lf 1450033)) (node (lf 1794255) (lf 1071955127135223822) (lf 1794255) (lf 1794255)) (node (lf 2023655) (lf 8781541973183208931348) (lf 2023655) (lf 2023655))) (node (node (lf 10268876937) (lf 13087506552) (lf 10268876937) (lf 10268876937)) (node (lf 516119) (lf 95667981582382) (lf 516119) (lf 516119)) (node (lf 117112149942421) (lf 936847140595564592) (lf 117112149942421) (lf 117112149942421)) (lf 3522823))) (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552453) (lf 1026927930309902400) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100905971869) (lf 123156846018604) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911075) (lf 8781388844198808289288) (lf 16040911075) (lf 16040911075))) (node (node (lf 147337511018500) (lf 3309923) (lf 147337511018500) (lf 147337511018500)) (node (lf 1342130966965354530) (lf 138548935262332) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 47833655336967) (lf 806222408020246540) (lf 47833655336967) (lf 47833655336967)) (node (lf 1657386792661942320) (lf 7231817309306648477710) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10182981044251920580612) (lf 107215269789760) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97318524526737) (lf 7084324427007554584600) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465223) (lf 936847138716516372) (lf 5436465223) (lf 5436465223)) (node (lf 17114816731) (lf 7674728324857902694426) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618172539944263818) (lf 878296496611885096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 1135009371148746810) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150809) (lf 1071960077420576828) (lf 14430150809) (lf 14430150809)) (lf 3260687))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 6912548903) (lf 1035944475614822484) (lf 6912548903) (lf 6912548903)) (node (lf 8523341855) (lf 1008911881727377460) (lf 8523341855) (lf 8523341855)) (node (lf 15302459560) (lf 5460875833932270125068) (lf 15302459560) (lf 15302459560))) (node (node (lf 9961593105864873598982) (lf 3457393) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103915728511117) (lf 810742500590780460) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477220814650114056) (lf 1112497969007476748) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023635) (lf 7305757407988951777294) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 878307490654584856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417827) (lf 774711505353801768) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 936847139119169562) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 7674737337554715590692) (lf 2089087) (lf 2089087))) (node (node (lf 253979) (lf 878304193461829676) (lf 253979) (lf 253979)) (node (lf 12416524441) (lf 139653010391166) (lf 12416524441) (lf 12416524441)) (node (lf 23354900564) (lf 936857582130823238) (lf 23354900564) (lf 23354900564)) (lf 3490073)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 19327877150) (lf 107214061633582) (lf 19327877150) (lf 19327877150)) (node (lf 68723839311931) (lf 783713204097630238) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 5682236760618164142088) (lf 15504007331) (lf 15504007331))) (node (node (lf 9740205152083657170950) (lf 3342667) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 1144039662764933220) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 1112470480947937288) (lf 106115557171377) (lf 106115557171377)) (node (lf 138554170245292) (lf 7231862344203410636812) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 114908697043081) (lf 3391869) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524477583) (lf 1135006071808557108) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 882783596854009870) (lf 14027399305) (lf 14027399305)) (node (lf 16980549861) (lf 7231916391796985692180) (lf 16980549861) (lf 16980549861))) (node (node (lf 7895918115861830975622) (lf 107214867234874) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 1035922482765021228) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1071955128611618852) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 8781541999571487998020) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 954870335869190202) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 1008905284120641580) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876133) (lf 6051225685288554807304) (lf 1876133) (lf 1876133))) (node (node (lf 7379382255801213173892) (lf 3195229) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 92369446895656) (lf 101716705222793) (lf 101716705222793)) (node (lf 55531042021381) (lf 891787497708085256) (lf 55531042021381) (lf 55531042021381)) (node (lf 110621361574202983892762670) (lf 7674737324360576057356) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10134659219) (lf 107213659177000) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 138548129792120) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925315) (lf 738671710735466516) (lf 1925315) (lf 1925315)) (node (lf 206716307161144) (lf 7674584209669826576410) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 1269787) (lf 878294296917508126) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 864790094971142196) (lf 1515687) (lf 1515687)) (node (lf 134704470204565) (lf 1071953476324278320) (lf 134704470204565) (lf 134704470204565)) (lf 3260681))) (node (node (node (lf 11074183301) (lf 3195197) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 1135014321366990912) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808194401632412) (lf 7379562416274619760686) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15503777959) (lf 7674638242969750470664) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094042157) (lf 810734804009386014) (lf 4094042157) (lf 4094042157)) (node (lf 98531217821732469624815622) (lf 738667308125552652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007699) (lf 6493992582353198022670) (lf 1007699) (lf 1007699))) (node (node (lf 99516071190675) (lf 15033983120) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 9297933715856727310360) (lf 106114751766697) (lf 106114751766697)) (node (lf 647239) (lf 1071955127537877012) (lf 647239) (lf 647239)) (node (lf 9372081034554964132026) (lf 8781587012478017601562) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186389) (lf 878307491728326696) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639541) (lf 1135012669683630144) (lf 8120639541) (lf 8120639541)) (node (lf 15101239497) (lf 891820486345408580) (lf 15101239497) (lf 15101239497)) (lf 3490067))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 1144030866671910996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114341567) (lf 1008922876843819060) (lf 17114341567) (lf 17114341567)) (node (lf 909419) (lf 7231763265011608305676) (lf 909419) (lf 909419))) (node (node (lf 96217938927759) (lf 3391859) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992677) (lf 954857688666898476) (lf 12684992677) (lf 12684992677)) (node (lf 13490512069) (lf 1112503466565697548) (lf 13490512069) (lf 13490512069)) (node (lf 2056371) (lf 7674728318260832927758) (lf 2056371) (lf 2056371))) (node (node (lf 1677910035) (lf 123158389784600) (lf 1677910035) (lf 1677910035)) (node (lf 1466531) (lf 954855490448949288) (lf 1466531) (lf 1466531)) (node (lf 184725470322760) (lf 792723702357032996) (lf 184725470322760) (lf 184725470322760)) (node (lf 17114816751) (lf 7305757426680649449520) (lf 17114816751) (lf 17114816751))) (node (node (lf 516127) (lf 954870334929666092) (lf 516127) (lf 516127)) (node (lf 67624193466427) (lf 1144039660147687524) (lf 67624193466427) (lf 67624193466427)) (node (lf 23354900564) (lf 1071965570952183878) (lf 23354900564) (lf 23354900564)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1335429) (lf 1335429)) (node (lf 811043) (lf 878307492533633076) (lf 811043) (lf 811043)) (node (lf 35738221977645) (lf 6641602578033813061672) (lf 35738221977645) (lf 35738221977645)) (node (lf 55531981545509) (lf 7231763262812585050120) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 110510650499207) (lf 3260753) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824421) (lf 1144040762276560998) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194305118384) (lf 806234502379896840) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129856929895) (lf 6936768482219049484300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 936828446616682632) (lf 3539325) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403384938639) (lf 1135009370343440442) (lf 131403384938639) (lf 131403384938639)) (node (lf 876611) (lf 891790796242968590) (lf 876611) (lf 876611)) (node (lf 16443547829) (lf 7231970434992514236436) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677893641) (lf 116558702665812) (lf 1677893641) (lf 1677893641)) (node (lf 9002839869819446395028) (lf 1144008873822109740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933445) (lf 882802288551682096) (lf 5704933445) (lf 5704933445)) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 107214866874426) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 1008908582655574060) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443547845) (lf 7305604282303086018568) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399556) (lf 3342685) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6789194545579406164104) (lf 102265051545658) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940565910645915652) (lf 936823494652878856) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1144045712696983726) (lf 6493920524759159963662) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161240211) (lf 95667176431662) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 837755302798901272) (lf 62125695672361) (lf 62125695672361)) (node (lf 8634058124478226382986) (lf 1112485874916261908) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389615675) (lf 7305703371390492999706) (lf 8389615675) (lf 8389615675))) (node (node (lf 155035032051730) (lf 837756396606275614) (lf 155035032051730) (lf 155035032051730)) (node (lf 1466535) (lf 98966516465716) (lf 1466535) (lf 1466535)) (node (lf 5839052823) (lf 891816085010481203) (lf 5839052823) (lf 5839052823)) (lf 3195149))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 1026930679290298440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592315) (lf 900815590502498350) (lf 4362592315) (lf 4362592315)) (node (lf 15504023721) (lf 7674692286165279014920) (lf 15504023721) (lf 15504023721))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094009357) (lf 774711504548495400) (lf 4094009357) (lf 4094009357)) (node (lf 8486430125394151096454) (lf 806241099718197260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 7674584203072756809742) (lf 679987) (lf 679987))) (node (node (lf 117108525703317) (lf 13087408248) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544936) (lf 1008908581313396760) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 647183) (lf 1112479278249050138) (lf 647183) (lf 647183)) (node (lf 1711436586065756220) (lf 8781442902787499622436) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 86321998758028) (lf 1035935127954047016) (lf 86321998758028) (lf 86321998758028)) (node (lf 3825541145) (lf 116558702510164) (lf 3825541145) (lf 3825541145)) (node (lf 123159665344712) (lf 936856482619195460) (lf 123159665344712) (lf 123159665344712)) (lf 3227925))) (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 117660831383638) (lf 15503532199) (lf 15503532199)) (node (lf 12819226783) (lf 1035945570093285462) (lf 12819226783) (lf 12819226783)) (node (lf 1925347) (lf 6051198665889813790732) (lf 1925347) (lf 1925347))) (node (node (lf 6420178585566483398790) (lf 3539315) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 94567664648236) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 1112519959240359948) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224480056518695862450) (lf 8781587005880947834894) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838659603) (lf 107212585238552) (lf 5838659603) (lf 5838659603)) (node (lf 31339638464533) (lf 92369446699048) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 882795691481915428) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114833121) (lf 7674728336952530599984) (lf 17114833121) (lf 17114833121))) (node (node (lf 4228112399) (lf 107213927350316) (lf 4228112399) (lf 4228112399)) (node (lf 8254873627) (lf 138548935098480) (lf 8254873627) (lf 8254873627)) (node (lf 192420306862110) (lf 1112519963803762768) (lf 192420306862110) (lf 192420306862110)) (lf 3178785))))) (node (node (node (node (node (lf 286725) (lf 3326241) (lf 286725) (lf 286725)) (node (lf 104464276209814) (lf 878307492130979886) (lf 104464276209814) (lf 104464276209814)) (node (lf 1126004373065261234) (lf 6420241643651337650206) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 6493884492663606050824) (lf 6913040483) (lf 6913040483))) (node (node (lf 22541666164743) (lf 3490121) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503515783) (lf 15033983088) (lf 15503515783) (lf 15503515783)) (node (lf 4362592317) (lf 630578722608611336) (lf 4362592317) (lf 4362592317)) (node (lf 16980467885) (lf 8781316788803793485836) (lf 16980467885) (lf 16980467885))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026184060943) (lf 123156980432942) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399365) (lf 738668407637180430) (lf 14027399365) (lf 14027399365)) (node (lf 8121131061) (lf 6493992585651732906004) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893319) (lf 92369446854696) (lf 10268893319) (lf 10268893319)) (node (lf 93091568007182266614972436) (lf 837764099160358956) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839167571) (lf 891811143516471332) (lf 5839167571) (lf 5839167571)) (node (lf 17047716032) (lf 7305793462074738245692) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 1204363) (lf 3260715) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1035935128759353396) (lf 1351717) (lf 1351717)) (node (lf 11658900736126696767532) (lf 6862972516317008347180) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1876195) (lf 6051198663690790535176) (lf 1876195) (lf 1876195))) (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 139651063988344) (lf 11342766217) (lf 11342766217)) (node (lf 811075) (lf 1112485874110955528) (lf 811075) (lf 811075)) (node (lf 69826572574767) (lf 7231970430594467725324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 105562780926016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1925325) (lf 936826795805245454) (lf 1925325) (lf 1925325)) (node (lf 974951) (lf 7674728321559367811092) (lf 974951) (lf 974951))) (node (node (lf 10268893333) (lf 126456924700774) (lf 10268893333) (lf 10268893333)) (node (lf 417831) (lf 123156980531246) (lf 417831) (lf 417831)) (node (lf 12544308434414017740820) (lf 891811144321777712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 954870336271843392) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472861) (lf 1008916279237083180) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029808136231) (lf 7231862342004387381256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 17985282052) (lf 3318163) (lf 17985282052) (lf 17985282052)) (node (lf 1342104577880981538) (lf 15033663632) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8412670172895966150788) (lf 1071955126732570632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 202317723713616) (lf 8781316789903305113614) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46732801122323) (lf 102264246198330) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333678124) (lf 6420241640352802766872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 13758931085) (lf 891811142442729492) (lf 13758931085) (lf 13758931085)) (node (lf 16980599019) (lf 7674692296060883664922) (lf 16980599019) (lf 16980599019))) (node (node (lf 102815008776339) (lf 107212987826206) (lf 102815008776339) (lf 102815008776339)) (node (lf 1368215) (lf 1026922980091658298) (lf 1368215) (lf 1368215)) (node (lf 118211661586583) (lf 936852084572684348) (lf 118211661586583) (lf 118211661586583)) (lf 3162383))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 1008908583192444980) (lf 8523341883) (lf 8523341883)) (node (lf 126459139653800) (lf 7674737322161552801800) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1216014782356905990) (lf 3375473) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103915728511141) (lf 123156577779752) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 891789696731340812) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 7674638246268285353998) (lf 2007251) (lf 2007251))) (node (node (lf 6641530511650192507012) (lf 878294296514854936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 123155906789406) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 891797393312735258) (lf 16040714439) (lf 16040714439)) (node (lf 16980549821) (lf 7305793448880598712356) (lf 16980549821) (lf 16980549821))) (node (node (lf 1302559) (lf 878297596391964716) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 15033663600) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 1112519962998456388) (lf 14698569883) (lf 14698569883)) (lf 3375385)))) (node (node (node (node (lf 548871) (lf 3260709) (lf 548871) (lf 548871)) (node (lf 158333969612824) (lf 1035935128356700206) (lf 158333969612824) (lf 158333969612824)) (node (lf 1548349) (lf 7822203200455068467230) (lf 1548349) (lf 1548349)) (node (lf 106993846205060452603936802) (lf 7674476113383164837896) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 9740205143286557491204) (lf 3244363) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 22542605918217) (lf 125357412712548) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 1112467182413004808) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 138554170441932) (lf 7674539165976971395084) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 114908697059465) (lf 3187075) (lf 114908697059465) (lf 114908697059465)) (node (lf 7449468943) (lf 900818891184865332) (lf 7449468943) (lf 7449468943)) (node (lf 13490495625) (lf 1112485874513608718) (lf 13490495625) (lf 13490495625)) (node (lf 7852564565) (lf 7674584206371291693076) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 107214061928494) (lf 10671546503) (lf 10671546503)) (node (lf 134702591025317) (lf 963864888726962220) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698586323) (lf 936838890433151012) (lf 14698586323) (lf 14698586323)) (node (lf 16913268928) (lf 8781541995173441486908) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 1144021519816441908) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187757) (lf 6862999537914772619308) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789605) (lf 7305577260705321746440) (lf 15369789605) (lf 15369789605))) (node (node (lf 110511187435657) (lf 3473751) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168319113) (lf 810731505474502680) (lf 101716168319113) (lf 101716168319113)) (node (lf 1859779) (lf 882803942382665736) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 7305793435686459179020) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 13087506576) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 15033565304) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925327) (lf 1112519959374577678) (lf 1925327) (lf 1925327)) (node (lf 2023639) (lf 8781587009179482718228) (lf 2023639) (lf 2023639))) (node (node (lf 12416393365) (lf 138548935098435) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123072213014) (lf 1135002774078980142) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 1112503468981616688) (lf 16443416773) (lf 16443416773)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (node (lf 125905692598437) (lf 1035935129564659776) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905906333) (lf 7084360467899201519662) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007367) (lf 6936768480020026228744) (lf 15504007367) (lf 15504007367))) (node (node (lf 86321394720901) (lf 3375461) (lf 86321394720901) (lf 86321394720901)) (node (lf 1342130966965370914) (lf 139648446890110) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 98531217821735768226848834) (lf 806225706555179020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 202317723467824) (lf 7305604285601620901902) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10182981059645284720658) (lf 109964250185800) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 106114751783081) (lf 7822194189957278826520) (lf 106114751783081) (lf 106114751783081)) (node (lf 663631) (lf 936830094340128788) (lf 663631) (lf 663631)) (node (lf 17114816699) (lf 8781532969282489057306) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618171440365453450) (lf 878297596123529256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543157) (lf 1144016570403504186) (lf 4362543157) (lf 4362543157)) (node (lf 15101255881) (lf 1112519962461585468) (lf 15101255881) (lf 15101255881)) (lf 3293455))) (node (node (node (lf 79187223900077411688054791) (lf 3227973) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 3154436131) (lf 116561319690324) (lf 3154436131) (lf 3154436131)) (node (lf 12953575611) (lf 864790092018352180) (lf 12953575611) (lf 12953575611)) (node (lf 1925227) (lf 6051171644292049518604) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685025453) (lf 837764098355052588) (lf 12685025453) (lf 12685025453)) (node (lf 1477224663142137864) (lf 936825693676134412) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023603) (lf 7674692289463813898254) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 900827138058944536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 783718704608559144) (lf 417811) (lf 417811)) (node (lf 184723389923400) (lf 1071941381091909658) (lf 184723389923400) (lf 184723389923400)) (node (lf 8523833455) (lf 8781541981979301953572) (lf 8523833455) (lf 8523833455))) (node (node (lf 2080563215) (lf 864785690951942188) (lf 2080563215) (lf 2080563215)) (node (lf 864792845361676440) (lf 125354795466852) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2850900) (lf 1112503470458011718) (lf 2850900) (lf 2850900)) (lf 3522841)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375401) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 19327877144) (lf 1135014320159031342) (lf 19327877144) (lf 19327877144)) (node (lf 33539064504365) (lf 9371729702649489375262) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772442787) (lf 6051171642093026263048) (lf 15772442787) (lf 15772442787))) (node (node (lf 9740205152083657170948) (lf 3178833) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31338833158153) (lf 126456924340326) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559225) (lf 693629112828510216) (lf 12953559225) (lf 12953559225)) (node (lf 1135035764260307116) (lf 7305649320498383061004) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 114910844559501) (lf 3416479) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015240155279) (lf 864793392700719162) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646729) (lf 882803942785318926) (lf 1646729) (lf 1646729)) (node (lf 16980549845) (lf 7305703368091958116372) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 107215269888064) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 94568469889068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 846773490995847216) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 8781587035567761784900) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 123158390063162) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100906021045) (lf 810742498443296812) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547845) (lf 6493947543058389352456) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3244381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416589993) (lf 94568470151212) (lf 12416589993) (lf 12416589993)) (node (lf 11953940565910847266882) (lf 891811141637423112) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 140203773452495) (lf 8781541968785162420236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 94567664803884) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 756690509506084888) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925339) (lf 1112479277846396948) (lf 1925339) (lf 1925339)) (node (lf 2056315) (lf 8781388854094412939290) (lf 2056315) (lf 2056315))) (node (node (lf 1270046982769172498) (lf 774706006654812190) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1515671) (lf 123157383184436) (lf 1515671) (lf 1515671)) (node (lf 1098995421161226388) (lf 1112519961656279088) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3277117) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 954873085252239432) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 8412580084404233699374) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407143526599) (lf 8781442887394336833544) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 3506533) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702989) (lf 837756401773658142) (lf 3288702989) (lf 3288702989)) (node (lf 98531217821735768159698950) (lf 806234502648332300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007667) (lf 6936714440123032567822) (lf 1007667) (lf 1007667))) (node (node (lf 99516339626131) (lf 125357412974692) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390276241) (lf 1008901984243531800) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449731143) (lf 1071938083161489428) (lf 7449731143) (lf 7449731143)) (node (lf 2072701) (lf 7231916400593078714404) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 900827139132686376) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 123158725361736) (lf 4362543145) (lf 4362543145)) (node (lf 15101239449) (lf 1112497972765573188) (lf 15101239449) (lf 15101239449)) (lf 3522835))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 11342766243) (lf 123159665205334) (lf 11342766243) (lf 11342766243)) (node (lf 12819325103) (lf 1008911882130030650) (lf 12819325103) (lf 12819325103)) (node (lf 876643) (lf 7305550241306580729868) (lf 876643) (lf 876643))) (node (node (lf 113810124972175) (lf 3424627) (lf 113810124972175) (lf 113810124972175)) (node (lf 11611185293) (lf 123156846215212) (lf 11611185293) (lf 11611185293)) (node (lf 110514274869385) (lf 1071933684510515212) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 8781532962685419290638) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 1026927927625547800) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 123156577878056) (lf 1466515) (lf 1466515)) (node (lf 123709085524113) (lf 846766893926080548) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114816703) (lf 7674692308155511570480) (lf 17114816703) (lf 17114816703))) (node (node (lf 2080595991) (lf 123156845584428) (lf 2080595991) (lf 2080595991)) (node (lf 4094124059) (lf 126454307160166) (lf 4094124059) (lf 4094124059)) (node (lf 23354900564) (lf 1112519963132674118) (lf 23354900564) (lf 23354900564)) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3506473) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 900827139937992756) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 7084324435803647606824) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328208785445) (lf 7305550239107557474312) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 92919001325703) (lf 3293521) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 13087211632) (lf 92919941079177) (lf 92919941079177)) (node (lf 1597507) (lf 738665113665699848) (lf 1597507) (lf 1597507)) (node (lf 69826572574827) (lf 7231916387398939181068) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7674638247921714299016) (lf 3359103) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131404458745999) (lf 900825488254632000) (lf 131404458745999) (lf 131404458745999)) (node (lf 181426532761666) (lf 891811142040076302) (lf 181426532761666) (lf 181426532761666)) (node (lf 16443416757) (lf 7305757411287486660628) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410069) (lf 116561320050772) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 837765198671986734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933397) (lf 882803945067020336) (lf 5704933397) (lf 5704933397)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608580) (lf 107214866939962) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557138589) (lf 9297996777246626889772) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547813) (lf 7674539163777948139528) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155211) (lf 3162463) (lf 1155211) (lf 1155211)) (node (lf 3959808045) (lf 105563586428992) (lf 3959808045) (lf 3959808045)) (node (lf 8412670172896167502018) (lf 936847137911209992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1076488969238724782) (lf 6936642382528994508814) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 95667175841838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 900805697582202904) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432133) (lf 846775146168942612) (lf 14027432133) (lf 14027432133)) (node (lf 8523833451) (lf 7674638252865355120666) (lf 8523833451) (lf 8523833451))) (node (node (lf 1270046982769172498) (lf 900827138461597726) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1466519) (lf 1135006072613863476) (lf 1466519) (lf 1466519)) (node (lf 12618104419007622332438) (lf 891816092325429308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244301))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 1035937878545055816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 9371846805035894243374) (lf 4362592303) (lf 4362592303)) (node (lf 15503794345) (lf 8781496930589865377800) (lf 15503794345) (lf 15503794345))) (node (node (lf 7527046286980976582794) (lf 3506535) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33538393350181) (lf 783718703803252776) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466154191170060422) (lf 846775145632071692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 111830139851395718072385586) (lf 8781388847497343172622) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516071190661) (lf 138551552508028) (lf 99516071190661) (lf 99516071190661)) (node (lf 797232803100295312) (lf 774706007795662878) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 7449731087) (lf 792718200235491354) (lf 7449731087) (lf 7449731087)) (node (lf 2072827) (lf 7231970443788607258660) (lf 2072827) (lf 2072827))) (node (node (lf 103364630364308) (lf 107213658914856) (lf 103364630364308) (lf 103364630364308)) (node (lf 8120639529) (lf 1135023664799907924) (lf 8120639529) (lf 8120639529)) (node (lf 123159665344664) (lf 1112503470323793988) (lf 123159665344664) (lf 123159665344664)) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3375433) (lf 13355901063) (lf 13355901063)) (node (lf 11745419427) (lf 1135024766928781398) (lf 11745419427) (lf 11745419427)) (node (lf 17114325167) (lf 135802974158899) (lf 17114325167) (lf 17114325167)) (node (lf 2056427) (lf 6493920523659648335884) (lf 2056427) (lf 2056427))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719399) (lf 1144008873016803372) (lf 3288719399) (lf 3288719399)) (node (lf 1646791) (lf 666610813599121422) (lf 1646791) (lf 1646791)) (node (lf 2007157) (lf 7231817312605183361044) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 5838725143) (lf 5838725143)) (node (lf 33538661720085) (lf 1134999475544096808) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229322190992) (lf 882803944261713956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114833089) (lf 8781532981377116962864) (lf 17114833089) (lf 17114833089))) (node (node (lf 87421577519247) (lf 107213927415852) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124558541550665754) (lf 139648446742640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 192422991282206) (lf 5239505895649074839560) (lf 192422991282206) (lf 192422991282206)) (lf 3211553))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 548869) (lf 548869)) (node (lf 104464276209806) (lf 900827139535339566) (lf 104464276209806) (lf 104464276209806)) (node (lf 9224227824150620029082) (lf 6862963501421172195358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 6936606350433440595976) (lf 7181475939) (lf 7181475939))) (node (node (lf 40134925950983) (lf 3539273) (lf 40134925950983) (lf 40134925950983)) (node (lf 8486285992611741450374) (lf 15033983096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592305) (lf 1112466082901360648) (lf 4362592305) (lf 4362592305)) (node (lf 16980418733) (lf 6051225687487578062860) (lf 16980418733) (lf 16980418733))) (node (node (lf 97316511015053) (lf 3473785) (lf 97316511015053) (lf 97316511015053)) (node (lf 3154436111) (lf 95667176210478) (lf 3154436111) (lf 3154436111)) (node (lf 114912455598217) (lf 806234502782550030) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389566565) (lf 6936714443421567451156) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429659287) (lf 107213659275304) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 864785696924631084) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 1112497970618089508) (lf 5704933395) (lf 5704933395)) (node (lf 139654889996480) (lf 7674728343549600366652) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 107214464221236) (lf 29139809902627) (lf 29139809902627)) (node (lf 11658900734477227950124) (lf 7084333445201925619756) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15369789637) (lf 6493920521460625080328) (lf 15369789637) (lf 15369789637))) (node (node (lf 110510650499205) (lf 3359063) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716705222821) (lf 85772108693528) (lf 101716705222821) (lf 101716705222821)) (node (lf 1614019) (lf 846751500763291656) (lf 1614019) (lf 1614019)) (node (lf 62129856700463) (lf 7305757406889440149516) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1543675923) (lf 107212585435160) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 1135012668878323776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679499) (lf 1112503466699915278) (lf 1679499) (lf 1679499)) (node (lf 974935) (lf 8781532965983954173972) (lf 974935) (lf 974935))) (node (node (lf 10268893321) (lf 13087506544) (lf 10268893321) (lf 10268893321)) (node (lf 417815) (lf 1026916383021891630) (lf 417815) (lf 417815)) (node (lf 14295916741) (lf 891809491229130800) (lf 14295916741) (lf 14295916741)) (lf 3424519))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 963877535526600768) (lf 125906229436579) (lf 125906229436579)) (node (lf 103915996946589) (lf 900814490990870572) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400242012121219110) (lf 7305649318299359805448) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 147337511018500) (lf 3342687) (lf 147337511018500) (lf 147337511018500)) (node (lf 1342130966160048162) (lf 10470162544) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1630279) (lf 1071931486091722760) (lf 1630279) (lf 1630279)) (node (lf 202317723713584) (lf 6051225688587089690638) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801155093) (lf 107214867136570) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333661736) (lf 6641602569237720039448) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1679501) (lf 891794098066341908) (lf 1679501) (lf 1679501)) (node (lf 16980599003) (lf 8781496940485470027802) (lf 16980599003) (lf 16980599003))) (node (node (lf 6862900449933387776138) (lf 107212987891742) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 102265051283514) (lf 2023591) (lf 2023591)) (node (lf 1108003719927611542) (lf 1112503469786923068) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211535))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 2751782947) (lf 123159530987604) (lf 2751782947) (lf 2751782947)) (node (lf 4228243487) (lf 9297996781644673400884) (lf 4228243487) (lf 4228243487)) (node (lf 126459139653800) (lf 8781541966586139164680) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1216014783430647814) (lf 3408241) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318390243469) (lf 92368641327144) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 891811141905858572) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 8781442890692871716878) (lf 2007219) (lf 2007219))) (node (node (lf 7822122132367603810436) (lf 878296495538143256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 434227) (lf 86871888494622) (lf 434227) (lf 434227)) (node (lf 13893165199) (lf 891811142845382682) (lf 13893165199) (lf 13893165199)) (node (lf 2072765) (lf 7674728330355460833316) (lf 2072765) (lf 2072765))) (node (node (lf 2080595983) (lf 810742495423397932) (lf 2080595983) (lf 2080595983)) (node (lf 12953526441) (lf 15033663608) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 936857579513495603) (lf 16846119067) (lf 16846119067)) (lf 3408153)))) (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 19327598616) (lf 95666840666158) (lf 19327598616) (lf 19327598616)) (node (lf 35738222026805) (lf 1008901984646184990) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 8781280757807751200776) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740205152082650513412) (lf 3260747) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 125357412778084) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575613) (lf 806225706286743560) (lf 12953575613) (lf 12953575613)) (node (lf 138554170441900) (lf 6493992581253686394892) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 114910844559503) (lf 3219847) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049777679) (lf 954862086713409588) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712329) (lf 846754799298174990) (lf 1712329) (lf 1712329)) (node (lf 7852564533) (lf 8781388850795878055956) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429708439) (lf 98966516031540) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 123156846313516) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1112503468176310308) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 8781587031169715273788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3522863) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 878307492936286266) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187741) (lf 7084360466799689891884) (lf 106115557187741) (lf 106115557187741)) (node (lf 2007269) (lf 7674512142180183867400) (lf 2007269) (lf 2007269))) (node (node (lf 110512261177481) (lf 3539287) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416524453) (lf 123155504037912) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 882780301741817864) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 7674728317161321299980) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570256915) (lf 86871083409438) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622125) (lf 138553498665084) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695883) (lf 806229005626982420) (lf 1695883) (lf 1695883)) (node (lf 206716307161204) (lf 7231862351899992031258) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416393353) (lf 138551552606332) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 1144009973333737518) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 1071953475719815216) (lf 14295802005) (lf 14295802005)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 107215269527616) (lf 99517145063557) (lf 99517145063557)) (node (lf 9298023808194401697964) (lf 810743597954924590) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040911047) (lf 7231916385199915925512) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 3391845) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 774706006990356510) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 806229005090111500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958515) (lf 7674539167076483022862) (lf 958515) (lf 958515))) (node (node (lf 10182981059645083369476) (lf 116561319952468) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97318524493969) (lf 1008900884731887640) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449747535) (lf 1112503467102568468) (lf 7449747535) (lf 7449747535)) (node (lf 16846250171) (lf 7674737332057157451802) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539877081226) (lf 878300894658461736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639465) (lf 123158188490816) (lf 3825639465) (lf 3825639465)) (node (lf 15101255833) (lf 891820483057057843) (lf 15101255833) (lf 15101255833)) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 3154436103) (lf 116561319755860) (lf 3154436103) (lf 3154436103)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 7449960547) (lf 6493893502061884063756) (lf 7449960547) (lf 7449960547))) (node (node (lf 96216999387271) (lf 3539313) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686285) (lf 864785696119324716) (lf 11879686285) (lf 11879686285)) (node (lf 114912455614661) (lf 936847138179645452) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056419) (lf 8781496933888400261134) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 954870333587488792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 837761900137103400) (lf 1482931) (lf 1482931)) (node (lf 1513271052884099144) (lf 792723697793630244) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8523735103) (lf 8781587017975575740452) (lf 8523735103) (lf 8523735103))) (node (node (lf 253975) (lf 878307491996762156) (lf 253975) (lf 253975)) (node (lf 1531963) (lf 125354795532388) (lf 1531963) (lf 1531963)) (node (lf 23354900564) (lf 1071965570347876403) (lf 23354900564) (lf 23354900564)) (lf 3162395)))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 1144021519413788718) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 7379508364282998194206) (lf 68723570860085) (lf 68723570860085)) (node (lf 8634112179769926238370) (lf 6493893499862860808200) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 84122371432583) (lf 3211601) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920724719606218145828) (lf 126456924405862) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953559217) (lf 806229004821676040) (lf 12953559217) (lf 12953559217)) (node (lf 138553767592108) (lf 7674584201973245181964) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 114910844559497) (lf 3441021) (lf 114910844559497) (lf 114910844559497)) (node (lf 131404458762415) (lf 123157785739322) (lf 131404458762415) (lf 131404458762415)) (node (lf 647235) (lf 882783600276701198) (lf 647235) (lf 647235)) (node (lf 16980549813) (lf 7674638249566820237332) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 109961632899144) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 94568469954604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8043744303020015894674) (lf 846775148047990832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260675) (lf 8781587036667273412678) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3260721) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1026927929907249210) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399599773) (lf 9297969755648862617644) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547813) (lf 6936669400828223897608) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 3277149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653513) (lf 95667981778990) (lf 11879653513) (lf 11879653513)) (node (lf 11953868501719538221060) (lf 891787500996575240) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140203773452463) (lf 8781587004781436207116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 94567664214060) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 774704908015599640) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794187) (lf 792714901700608020) (lf 1794187) (lf 1794187)) (node (lf 8523849851) (lf 6936768489915630878746) (lf 8523849851) (lf 8523849851))) (node (node (lf 155033153003538) (lf 878296495940796446) (lf 155033153003538) (lf 155033153003538)) (node (lf 2023609) (lf 1026919681556774964) (lf 2023609) (lf 2023609)) (node (lf 1761367) (lf 882808893070671932) (lf 1761367) (lf 1761367)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3309885) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 963880284506996808) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808193998979228) (lf 864786793483468846) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870067985174806694) (lf 7231970428395444469768) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 3359079) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094009381) (lf 900806796556959774) (lf 4094009381) (lf 4094009381)) (node (lf 8486466157489772093634) (lf 738667312688955404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 811091) (lf 7231862345302922264590) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 126456924602470) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 783709905562746904) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302181903) (lf 738675004706947098) (lf 5302181903) (lf 5302181903)) (node (lf 8389615677) (lf 7305703376888051138596) (lf 8389615677) (lf 8389615677))) (node (node (lf 103914386137229) (lf 963877533915988008) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543129) (lf 123159530668116) (lf 4362543129) (lf 4362543129)) (node (lf 14295834777) (lf 936856480001851443) (lf 14295834777) (lf 14295834777)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 11745435815) (lf 1035945575126450262) (lf 11745435815) (lf 11745435815)) (node (lf 12819325087) (lf 9298023806540972556346) (lf 12819325087) (lf 12819325087)) (node (lf 1007723) (lf 7674485122781442850828) (lf 1007723) (lf 1007723))) (node (node (lf 96217938911367) (lf 3473779) (lf 96217938911367) (lf 96217938911367)) (node (lf 12684992653) (lf 1026915282704957484) (lf 12684992653) (lf 12684992653)) (node (lf 14027399367) (lf 1071955127001006092) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 7674737325460087685134) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 1035935126880305176) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 1035920283741765672) (lf 1482805) (lf 1482805)) (node (lf 1008921229322191048) (lf 846775147242684452) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718399) (lf 8781496952580097933360) (lf 17114718399) (lf 17114718399))) (node (node (lf 2080595983) (lf 1026927928967725100) (lf 2080595983) (lf 2080595983)) (node (lf 8254890043) (lf 1135033560404557926) (lf 8254890043) (lf 8254890043)) (node (lf 8523538463) (lf 1071971067906097203) (lf 8523538463) (lf 8523538463)) (lf 3293467)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 954870335466537012) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311917) (lf 7379472340983537303592) (lf 68723839311917) (lf 68723839311917)) (node (lf 1603345245797105732) (lf 7674485120582419595272) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 110511187370119) (lf 3342673) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766245) (lf 138551552344176) (lf 11342766245) (lf 11342766245)) (node (lf 565315) (lf 1112479277041090568) (lf 565315) (lf 565315)) (node (lf 62129856929839) (lf 7305703363693911605260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 936845489248256140) (lf 3383707) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 855780697969049742) (lf 123158188392512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695949) (lf 1112497969141694478) (lf 1695949) (lf 1695949)) (node (lf 1135041811574325428) (lf 7674692292762348781588) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3825410057) (lf 117660831678550) (lf 3825410057) (lf 3825410057)) (node (lf 466995) (lf 864786796436258862) (lf 466995) (lf 466995)) (node (lf 7852433477) (lf 882802291974373424) (lf 7852433477) (lf 7852433477)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552483) (lf 1135014320964337722) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472885) (lf 7379562415175108132908) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369543845) (lf 8781343808202534502408) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171595) (lf 3211615) (lf 1171595) (lf 1171595)) (node (lf 7181033517) (lf 109961632940104) (lf 7181033517) (lf 7181033517)) (node (lf 7822338331541218279556) (lf 936823497270362120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144045712696787118) (lf 7231790287708884205582) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1220629) (lf 107214061830190) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 123155772538904) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712333) (lf 882803943187972116) (lf 1712333) (lf 1712333)) (node (lf 8523833403) (lf 8781442897289941483546) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421711769747) (lf 954870333990141982) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564839) (lf 864793393506025530) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 891816088298897468) (lf 14430134471) (lf 14430134471)) (lf 3260685))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 109964249923656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 954858786031042606) (lf 4362592287) (lf 4362592287)) (node (lf 15369576617) (lf 7305793433487435923464) (lf 15369576617) (lf 15369576617))) (node (node (lf 7527046286980775231620) (lf 3539303) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 837761899331797032) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489704943750) (lf 1112492471449255948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023669) (lf 6936768483318561112078) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 139651064135806) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544912) (lf 783713207050420254) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 806241100657721370) (lf 14027448519) (lf 14027448519)) (node (lf 16980598973) (lf 7305757420083579682852) (lf 16980598973) (lf 16980598973))) (node (node (lf 103364630364300) (lf 107213658980392) (lf 103364630364300) (lf 103364630364300)) (node (lf 8120639513) (lf 123159664885846) (lf 8120639513) (lf 8120639513)) (node (lf 117661972889752) (lf 1071964470836232243) (lf 117661972889752) (lf 117661972889752)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3408201) (lf 13356032135) (lf 13356032135)) (node (lf 15503515811) (lf 1144031966183538774) (lf 15503515811) (lf 15503515811)) (node (lf 17114325151) (lf 135805658841139) (lf 17114325151) (lf 17114325151)) (node (lf 16040943843) (lf 7231790286609372577804) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228259887) (lf 837765197866680366) (lf 4228259887) (lf 4228259887)) (node (lf 13490512009) (lf 806225706689396750) (lf 13490512009) (lf 13490512009)) (node (lf 8389599349) (lf 7305604288900155785236) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517438318590189256710) (lf 1144021517937393688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64325524299813) (lf 1144006674798854184) (lf 64325524299813) (lf 64325524299813)) (node (lf 1008921229322158224) (lf 882795694904606756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114603713) (lf 7674737344151785357360) (lf 17114603713) (lf 17114603713))) (node (node (lf 105014032031887) (lf 1135014320024813612) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559963) (lf 138548935098488) (lf 105016045559963) (lf 105016045559963)) (node (lf 192422991216670) (lf 5460866824533992112136) (lf 192422991216670) (lf 192422991216670)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p43246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40dc45948b7a1ee22da307c66b0cd2183c32b512180920ac4131511f894e14f425f511d8f5e1eee48787baa237129c02b84c09f630dc47d85119916e2384437511787620c8288ad0010689444e0378047016144463bb831d0d7d442e238910b0411443e1f490f10361101e1b88477080d44364e589ef06662792885c3b5093544260ca910786ee05aa3f7c7ef029624343eb510589160d1246dc90511b523ce47986dca20706ec00782caa20301340e8813502d943fe1fa8e3ca1fb008412e50fb83ca42fa87cc4e10cd543de47087b2a1eb17b4879d0c1112d1f663d78095921e1f62049c0950002024a878c3c1093543be3df8801042922064828880a1db053c3edc8fd0fb522ae48288aaa1d709dc190440586e21012874d07f041a439e3f7890d0ff543961fa8b62a1c701bc0829002a1c301bc02281050169201642d8804a17f02fc85f50df8916084a86ec3e10935436e253804b0a16130286cc1e50425435e12f838b079523c62a685591f2d229647888a4a1ab06540b350d386022ba2868c7490809433e25686fa90a7243c42950cd87d2126a865c38b02d5432648788b30be1431e17d82c690ab238442a50c587ea10923e1c85b0f85430e3b986be90032384400481f903e243441850c1921e22ca85fc101020642f60378122a17702f4037810501f942e6253854500a218e426050b78062031a85ac839113942ce32786bca16300c404750af82ce10f40b55077a14204a483b47f591c21fd23b2c3f503711d7e3af87650df542b6290852721570dd41b9802ca1530a4c11950a78c9e13cc26d4839918a20e2852c8bb0bd941ce01e9072804b009400c854701bd428e15c81a9016d428601c80c4886709ac7cd44038a8a037a1cbc37108660e641cb840300a6090c84fc13500594276025850b0985426e39b87230d4a1dc284cc36f02b20f941cc504b86e2412a84bc7370eb5425610c8fb69127224c28e509390d6225a848c03d211f031c846c56d21171f0c42d889ea09711dc20147b191fa1ec248ed04b123942168168382a10742148418527017a14bc05f85770afa144408c43fd86d20ff2844c11f129142163019083a10a030405f82032105421e48f891ca10702f405f9082a10b030405f81eb03e23b22841c11f125d42060fb81b6a0ff04a40db507da0e2031a83dc7c710d7243c43550798f72031283bc1b720eb3efc3dc5073818a12dc838c7c310b621ca837c4a10aae019c26880e520db21e447e87c8a0d722f44868894a0d3155c03380c920cf3f04072486590ca219c48d5065835602ca41fc905107d418e0a38382909f247c427506184920be2399c7210e65417e23d831ea0bb030441ec435202d1e763ce883d0705416e2248164a0b3189437d505782fa16142de4207840e0e0a82ac64b0df5414e2878576a0770d9c382872107a640ea828c47d0d793f5e0d5816a90830a5c1d68fd710291e863d0884087070d9c1c1504f922a2292822d045034141361b7843f07c21c5c1cc504b923e23fa821c3dd0e42410a824d0410531206e476881aa08f2184481c905120541163cf8908873b0dbc1ce503381820dc4819504385321cc4820c81b11da241a81fc36f07c20e6281ec3dd0e420d9c382822b20771cc41c08207a0562402101c2030782081a81cc20f0f7640de48787fca06b1e8443247e9920a1fa2819c46d080523c648a87e68f4b1e9447886dca063229c3f2502fa0561f9a816c85f2057245441e48438f4a210c1d64819920a206246bc91f11ad23ae47688eaa0531bcc1e550278e360e6a3f5c4e319691e7e3cf87eaa04b39242718e44a0470dc4394874d0df540861b7839687370dbc1cd501f835602da80ec22d052d229e48f88a6864b383470484e31c150c8e19183bf06490a1e10e8286a03721bc3eec8e10fb940661b884050dd20f2a1cac36f0729405e1b88749081140561b88402a0270eb47eb885c9f9f14740658fcf1111404605e804d01b1403e24c84910795403605e82f50a8e013c06d486d91fa21b27d6c0511f59402e18883ad105a241442344db8952136a804c0bd00a2151406d500785ce036a802c37503123eca801c0bf01fd40063dd890f10653ffe05f80fd01fe02d4059818f08f60fac7d94fb9817a3ee27fec90d103d1e5606387bd0f2a21b425c4ffb81923fe62f88ff78f7e209e47088b684fb09fc13e86bc8f331e644134ff58cf214ea7f9c871101f23144074ff18ac2158c1944fef88f60f2a7f6c6790d21208648788209fd70c140734fe98f8a201a7f3c0e71f773eec4104fe58ac615ea7dbc03b1f6e031a7f1c043052613947f0c061011d3f7e3398303058d3f76010801b1fb70adc05a4fd9922a23ca43ac90d10e93f5e48f88429fab0aa405a4fd38336083a7e8c81f1f9f24343dc4fcd80ce039a7e5c2b101693f2629f85610af53f1e17486909f8b039c7e1c519058d3f063dc87c5921a1f127dfc90d0fdd3ef63f88fbb921e1f1a7dcc54101b53ede11b8fb58f7a202e47e880a8b03158c07f457f8afe147c2c04fb38e5609ec1e54fb188f21d342034faf8ad2040a7d6c54509813eae39486b71f530a0c32b4fa78b8e061c2f14fa58c0a18827d1c0d103c53e861e683670462106c1c04f9f856a0a8c1e54c7b8e4a1c9c63d4f9d879a103c2464f9b8c0a191a7ccc23f049600b2397c7210e5d) (q (ReplayFast.packedGroup 6 0x52a8d4c04b2351486e25091e2a433142c05952178ec61bea487c7c10f721e643e2890ea42b00ec10c80cb24273f447ef52118aca19e4859520f8c624272906c5a1096d482e48287c70f760322904c78f23f5481e318850911c1481632786b90d7a11f418f82811f39480e1779008a403032c8f4c7c323d147fe4338f8ea3fb1d5434651fb8f72032a8fcc0570c7e47de27984c0a3eb0a2433191f38c8247c62a984d0a3df015c31f84c4a3db1e343c587430ef111e623c874d0ef141663179058a3d73e3c8f4c67323cf127c2ac8892a3cb156c86151e38ce6155444951e18c42228c4254fc39f86430a868c55d21a1477e28f91dd8a5a1a428edc05523b318c48ea51d79fa20b1a8eac5af0989474e40587bd0195474602b85430c7e142426051798aba45e28e7c7f50a39473630c8690a397127c03084e50f3621cc25b51c99fda3e3a8e3d1af238b19f433d91c38b4e16b437d51c18c9e0aac8dfc6330cc546f643991bb8f8603128dcc03d09ca44f48dbc22d097146d63198690a367012c2d7918ea36321d43d651af8a8618c434851ad809e0b9c06b51ab8b1e04f28d4c4f500ea02ca8d3c799058d46960c4818d0059468e3e280e4a3431fd43e580e4a33f0a241b0519d8c9e19828cdc7c701c9466638c85b4a32f007c059519584320b1a8c9c64f09ad46462cc918f8a1612fa8c6c0750059462e00982c6a313452c25c5187843246168bf82c6a30722c42f651818b3212fa8bfc829112545f62a2805101b145ee24f8892a2f3016c7f551778ef21e12314c21f0c5145d645088d8a2e70c3416349138ace244c7c55171862a10128b7c56700f60bec08145ab8b561bea8b6c039019545ae2d084ba8b1316742dc812b0b11457e7df915f036d45a60739167908a1f1a8b2c7d31245458e2cc85eca2c33efc0dd915f80221f8a8aec049055202c28adc1350391456672d9157806203128aac7e30f71428e8518f74a2a71594859515180b603928a7c319020145362b284d88c5318a43258616a223016c8a350d180b60c3407350c380b6039a853c56700f6040a851c30101d1415e15880b6a0a71d3423c8404a00f0c147e64fff83ee3e9e840800901c93e7627e84da9f37193c26d491f80f6219a150c2a105660f2a48ac56700f603f2489c4a10fc5243e073800b058d24363e2890586023f3247ec7c511f7016c47cc30101cd2106018884091ef01bc7ff4795807a1e5247ac72d1f4d02ee2a580ba91e715a488848ed8c06414a469c6812185234602390a2919f1c9c82b44338e4a10ca465c0bd200d23263928f9a8c931c9432446478e4a191a25bc49f096d12ee24f84ba896b127c25a44b9893e12e2398c7210e6116f639385bc8ee31c8c3b844d589421352266c4a10999134e25084d289a31284268438186ce0e021c2c3670709133e25084ce918b116c7ce48bd86e24342433c565214d1eae43387aa8f2f219c3cb485190ce2142417c867105d1fb643387ec9113241444447d3920a1f4a3d3c9050f4d216e48288d08f37216c3cd485990b62162414c85b1051204642d88108ff3216c3fc47e190b61f823e7c85b0f9d211648788448f23243c3c84809921e2022098c8c902611ea646487a8910b232444248a391da234a441c8ed1105228648a88f28f4724543d14891922a244a447c915119d01b648f806c9057247c415460d918a183242bc8c510ad09ce47e827282ff23f40bf479391fa1e4a43cc8fd10f1212648688488fc724343f1478f921a1e3a446c90d11791b7647d86dc911723e436e488991ea1b72425c8f70db91836465860c8b13228c2c448499142162228ec88f0a39211e446851c908b222c28e4813912214723f1c8890a390eb642583ac8fab21241d647d3908e0eb23e8c845075909ce409827282ff1f8c0bf41318fa604c23d5c7d502611e8e3e8813080db1e8c03647a78f4e01b23d4c7a900d91e5e3d5806c802b1e5c00a47918f2200523cdc79b00291e4e3c980148f1f1e3c00a4fcd8aae3f3284ec04b0981426e253909c880702f42014faf88d2426a0e5c0c10395071e06081c6839b03040e641cf8182073a26fc4a909bd135e25484d681f702fc07d4fad817e3eba081c0bf0205102e1b8840a88130dc420447798e521de20e4c0c10391165e255859681bb02f406e40df817a037a06bc0bd01ad12fe25384be827b0dd409e439986de0e627d4c72b1f51195e39586569f431c3c7d044dd8952137226cc4a909b1185e2568616897b129c25e44c5894e1312261c4a70985130625384c084470dcc1114101817e040207ec0bf01f9160605f858081b702f406d40d9817a03622e3c72d0b8d03fe2b480fe98f71c8463d48e1894e3eb2460c8e11181452e43587aea293159429d514783ee03928a2c3130795238e46288e28c6b189c31a86fa844f089c0a451438c821992420d0b1011a0f6c42047b790b61eda8a0c897227f1eec06240bb89ce15ba05cc0b9002e02ea89ec061216144ee28785e0a2730ac412e4fd9875a1b747ec884484c70abc1e5425b84c6006c12d40ff817e01e418d80fea26f0f841f48164a26b16342f4513383fa0f2a898c1d102c944be00781ba91e3154c478512d8a2a02ca895c2b9079544a63cc87f6a24f23fc397484d875a219c42647f1921e1fc2892c3e70935448e49190f792061cba81bc2151167) (ReplayFast.packedGroup 6 0x1ef443684b90c321ec43dc887500c244f41449236967b456477690cb1f16159c03d84d9167a1f52865cea9006203143de87b100c24a2c3ead2cb1e3d099e7548e5b006203143de886d0f621ee443a91591dda370c6e08dc51b8e3d848dc81b325be3e1c24f90cb002e008402c807b00ee01e47c584e5227a12dc25c9223011a0a242cf859b0c323c7c0cc819f04be47c41c5878f0796099c30484590c42228c3ea50cb9ec24b7c7c38ea91cb600c406287c311ba432c2728f8b1f3647aa865cf6125be3e1c24f91b91d52396c01880c50f7e20043de886d11ba456477680bf1b86371c25b84b92446166430c8f1f026a014c9718f8b0952159c26c802d0b86087486589150206048c1a7866aa197014c09a81e503fe083c1e5819521954b8e7b08ea925be3e1c24f8e5b24463c7c02991b9026a00c406287bd10da12e430c84b70b36167c0d987b10f7221d446e91591dda02fc6e08061227a0234144819923e21e3c10b802d04ba25341748122a3e304c446a86210c0a47c296fc8dd24852cf609f819b03c62cf42e78bd4848f091c01651b99cb623748ac8eed24863e1c96f807b1f1613948dc52df91ba490c7c38f451d52396c01880c50f7222348ac8eed25be13947c5856709b23e6c2db8f8f03d64b862ac85faa5bf23749218f87093e077c7a28ea91cb600c406287bf10021ef443687b91f7e12dc91185991e3e014c0f5928f20fe083c09290d51e3d4b76144866aa58f07ac83b528f83d606da113c2270f1d48de8f98664a45348a494548dd91ba4a3a85fc1ad2195237672d85091f0e1384754849f20e6166c2cf8031018a1ef443684b924461ec43dc88750f8637046e28061227a02340cc91b9036642fc30d82290f1e04c446e888b23e210cc2aa8671112542fe2708e5b0a123e1c030849f1d5200c406287b9111a21d43e190bf03ca154c2ff84d1246e1aa444950bf9d52138472d85091f0e127c9118f1f1ec200c406287bd0f6201840468195237204d4839859900a605ac1c5913d051221b425c86190f8645647768dc31b8e4b1c010807700f209741e582e924363e3c2b4831d217d4b1e75484e11cb614247c3849f24463c7c7b08031018a1ef43d884c7237204d4029913d051221b425c86190f72456477692c71eea048c07e8549246248da963d1591dda0ba4963891304ba040c10f8319245f195c33151b99cb63aa401880c50f7a1ec4030808d0332065489e83db10da12e424f90730b36167c2cc92231e3e1ee47df87c10f3245647768dc11b8a3d140ef922f1ec2489c30d91b904520a347ba878f024a059c00b891325b6040c0f283f903714b6e17d83191f1e4b6633982c69227456477685490ad2244c3398f8ea45f3d140ef8e5b1d5200c406287bd0f620184046819510da12e430c849f20e616649118f1f0f723efc8ac8eed00a648bc0b38123003e049491981b71f1e079496bc56901f94b5603b807907954b1e05f821d062600b429481029f8f150c7e3513383fe44ca95fc1cd03fe22f28accea922b24afc01c803d1e3e3e1c8d9c54323654afe75480c50f7e209c40087b9111a1f146e08dc5257e4b1a969c0c525a31ee4967c7c5253d4aee16c92baa59b02cc96080b6a2b33aa472d805b254e4562965c0552593150c2d784bea1cf439c10752c78ab607c494885fb0bfe03a410782130bda0194031846907ae161442688af0b794b1602d9290a587079c8d081b6a5830adc08f52bf80ce4ad475452bd8042097a95dc21904752056421881505314ae60d681a507954ade01e92b5a54e0312959cfbb01d145262549148a5634a4410792af90021f2a956c047203d4aae02480b3016e0aa408f52a980fe0f2a953c7b9254b1f14948c55b25214a8e0f3907ea543011c0d58166a53f019c2ab9290a53b019c2ab81e7253703947e080c4a5330ac43335297861a03a294ac47711793f1e31f8fc6a52703143dc87c5252307c4072528f89fa3e2a946d26901894a2e0cd808ca51349343e34f9b8aca3e6a7e2c63111c10fee18082191f890fe61fc83fb1fb14a1e10c82d1046605043c952858a8e0bd402780dea29319e48a4528385de0372940d07122d549fe32984dca4fb0b7c063527b8aca3e3c182926ea4f30864162525d807a497293bc5b724eb16642ef5273893e488a907c543241d49c60638b0d04562b8a937c55b03ee03a2936c1650e3a059a935c0c724d341c425c52678f8e1eec06352658cfa498e33d86faa4c305940b3871d2041497e26882fb0c821af292ec90d018d496e3aa85eaa4b30b648b9525785b23aa28b9c673043245ca92ac2d5216d48c616a9231216d494e02a84c0a4a3211445f524f894e150c29d524d8ce62112925c6790aca193c35e82fb23c94926144808ea487150c921524785f648428a3c55b228d4916013825ca48718fc88d522585be0a4c912913ca48318cc836c2ab0cd505be268906d1f9905a60b7801902d148fe01887c7247b1eec91dc2d5018d48e62f286faa46f018401887b90f7a21d43d8886d09a248d689e84b9096e181413586470e1a23644478620a46712842aa80c5246348ac3dc522f85d20aac029825d004e059a916c475117948ae33987e2a45344740624fc78cf23f1a913c2df1fc6489688e90b6a4471684839522185b242dc3dc87c521a1243648687b8a43f15a485d521d8b42))) (q (ReplayFast.packedGroup 6 0x4646426890aa1ab019c2ab80e4a147170c26c4eed806e12dc86a808c9b8f089c2a38eed044e23dc0268dc71f0e464493d8f4503a204d40f8855b21461f1c3e590c1100217b410790d58b324352851c1f1044e01340e880d90222428a93dc083093e23dc09f8dc11b8a079c2ad927b0f8e1f2c3f890c1108a200484081b90bda083c109812d025e1d042cf83d703421f9433a87a4a4f723dc0f3855b044e013494880590012019c9478f8b0fe222fc27f92dd0bf63dd42db927b09b14b7697c8226a323089c47b804d23223d14907c1d101b2037c1778120a3233bb46e38f871cb6016c2ad81f125221f1c3e487b110f21f2c40087f103724204096812f2322230424f8dc11b8a21143a091eb0b3e17ec2de88a90cea22828c8c03709ca1344046808f04d6067c435849f1b82371442284b709721d04305870d0dba213422d8212a3030954810514d8a1a483a78fc4e12301371e11388f7009a47626e1c5af232123de8a6822725ba371c6e1806f008a4c7c2708105016a4bd47c388f71f1602cc0d3912b265e15a47c78553093e3c7c33985a125da17b2997d0bb08f6438a996c5fb0b6e13628a6ceed263e138496e92f51f0e3c7c9968f8b00ea4cbc7ba855b03e216842f688b10f8a223407485fb060a16dc8a68f8ea6630c14074532fa5ba01d498f84e1044e01140888fdaa65b3bb497a8f871e3e019c995c5a123d54ca618082c4a52b073494a81c8a64f0ac412f532589fe23da991d31b096d23de2b3807509b623dc26c4b3d80ea2cf2990c00f058d3fae2ae8feaa63f4bd47c38f1f263b1684906931b90de209c2f6531987a61cc298bc30d1f994c561e28320a62708643c853118bf6223445852dda5ea3e1c78f85a11cb6066c020931109c217b445a87b10fb621b40a5916b0012186496e808aa6231684020920d10de21cc3ee87b7261b4c340a55305808201842729304a61f13f47cd530d80120232985c599096d4c260f29150a60f066c9585305a516452e8a5920ca60711dc0e65301861a4bfe7f39172a5fb1f1c3f89080a41b010490652fb91221d6a97cc11125ef0bbc06d52b183e24ac297ad207044d4bce2f385e50c69453e083914ea5e343042f652ed904e147296dc4bf246f16648f5c5ed25221f3c45d519b8d5e238c3e6519189e212fa8acc4a100ce079c3c8919aa197022c1bb828904b13aa6016891384fe184c1114227a2b23bb44898567044d2cf62808f9a854301bc085914505424642489d2db044f089c86580471d52244c01d91591dda01bc8f580c50f821efc4078799100248dc09a81ab0a2a2cf405b810305120bec97652ef8bf21a743f152ed92263aa47ba82df0076089417c8219058a0b1c11b83ef0cda18640e785230d2148de4898ea9007647ac7ba80c50f723efc3e0879905be089c023822522b23bb40378dc31b8e3d140ef81ab0a2a02dc4689261024a04cc0db912b03ca08647ef9236a5b7456477685691f1e15247c584a11d524b6c48952eb851208ca974c28925bf0ddc11952db80763f3e16c86731f9d495e1e591918352444a865d19121963aa4489803b23d63dd406287bf104e1ef443682df1e3e089417c92151f1e19e42d0916b0c32496c34751eb92260864754891300764564776822700de042c80182d901963f4496d50cb9b8e370c8ac8eed044e47ac8c88f87219602fc3154b3da2b23bb4113806f1b86371c0fe81ff23ce44ac0ca80b68c57012c2538543213a12fc31591c5167a470a8c8cf1f1d5246447c385a10bda22ec3e1925722d9464628f8227009646442f688bb0f864b7a895c2a522554b9e0d781a707954b963dd90a0a4af495c48952e3a51e4b867df9182a5bf428475452238ab21f8a8f5cea91e8a4b1c78f514581fa4514801517187ca0e6280fc7e11175244e1138f6100924564776806f22e23e1c8f59223203e3aa401e82271ec201248ac8eed00de3c7c85087b90f7a1efc3ed886d1002078c8b58619056202dc0ca91e725be071c48981c90206179c23a8404949712c452552df804e049412f83770291488e7b091eb244548de081831d1f1d488e8b88f872446089c02491591dda01bc80fc2b1203d488e7a28ea9007a03143dc8fbf1e3e47fe094928ea3e30c6c18e83caa2bb01bc085915ca3d7145411344cd8b6e13328a2c47b228945c686592429fab0124037810b1fa9432e2858226967b179c29d48dd826a07323eac53b039a1d3c20246278f5e1eec8ab42678f86031a113cea91cb600c48ac8eed11ba03143dc888d167a089c7c384e51f16159c03d84d90c4e3e6c2db81e525c23e3a113c2671d52396c01880c50f72223446e91591dda089c7c5856700f613642db862703ca17ec2ac91fe8c4f4564776807b0ace099c7548e5b006203143e08799122a040c09182d904324b6a113c4a100c2432c3ea8ea9006203143df88010f7a1f6c3d887b922b23bb46e18dc7027e066c0f1808b0526089c7ba812523ce07240e385230ea2189c295801722e2040a313c4bf0982189c8e151e783ca083a865cea9006203143de87db0f621ee47a287d500c212840cd8129044e022a59ec2671d52396c01880c50f7e209c3de886d0f8623748ac8eed1b82371459e8f87096e12e42cf859b0c36432c7c5807b1f363e3c8f385f10ce246e63d289110eb5432e7548e5b11ba2cf47c38031018a) (q (ReplayFast.packedGroup 6 0x51762ad8ec5122a153479684f703ca51642a08e850a9a3cb49d787bf1002083c0ca945b8c06178aa2cc54d1e5a15242bd54578a7a13bc25f54558be2514e8dd88baa8a304ec2cb544f9fee032aa26d0750189512e7cf83cb2893124c1ad54478ece1a3aa22cff70191510e2799242a8830cdc109543f8a82508293fc07f24fd4aa603e92a8a87b151425f543b81560fac0d85439a7fa1ee2a1bc55f0b8d50d602d9228898b0144262543380b61544a18d363011923d628881ab0bc5176e47a85daa85f0184272808ca85b017c421542b804e006c0b55429852e4104398539b870a40ac480939aa84f226c2b6542580f6159c26c51938aca464aa11c22d045e10a2a10c04501b1507e274856ca83b0df455c52bd802e4af2a0dc54f0d8615baa0cc05302d6505e013825ea323116c8c8541588222c2aa09caa71572051c560541186020d02a07c5510ad9503617180caa8171c0c39851a3970a2e0c2078b869887016c8d1808e987b04a401c93f5037530e632786bd063e30de03d8f9c985f30bc6218c37081e30f2617d40b1872105c617540b882610746165189806e4624a0453f382be4fca0c0c185030200b2a04c4e9006e0232a03c03d018d50162a880e6a807016c0308d1ca80300dc01a8d7ca7ff22542b853fd9f7e1f142ad8ffea7f7203c119528d807a4a329fcc18b00594fde29a852b0c961af29fac7f50f7e032a9f9c71d07354fc62a880e8a7df019c2ab80eaa7db14d4291868ca7d71bfc3ad53198e0a4c629f4c73b0eb54f9e48188e8a7cb213c488507d807a41f425b53e38a9615ba9f0c5350a564f7e39587290d714f7601a93db80b6023a9ecc07d09b54f5e02981648f2b127c3ca53d58f8a3f329e9d2fd24dd4f462b08576a0cf016c83353cfa1423fde7fb85eca79b4e7427193cb912e21ac90653c98a9a21129e3d3b9216d4f1623d8320a76b1eec3e293b501894f0e0c6818301654f0605980b504ee4b9a97cc04525f14efe88c85f290b3216445d53bd8ff222ea150c1ff03fa0a829ddd08b0ae14ee6018805b21860394858808d08ce05d4196826910814ede44a856c835306a41c48164a76b000407253b380c2133a9d8d093096d4ebe01e80c4a547066c094814b0fae3efc95153ad851242c29d5c56920054be62a392f8a75315a4871502f870a40bc0d046978e021cba347c68f0a4a1a5a821c08920853fbe37986e905063fba3a2c7450e8e14ea9d3c05509e24b229d2c0f304114e8e2348770a7430d0404782fb00b2040a9cfc30305914e76271856ca7371c1439853998e7e0ff29cbc07b0ace400a9cac7370ee14e4e38483d7083a418a84ec53d21394e462259098a71f1c0c94544078382101a9c6d06b0bf14e2e33c8692a713045406e53878a7e15da9c2d34301754e0e3368692a7030b9c06f537fa28215b29bec47f0ef14dee2cb9262a6f319b43f153778cda4dd63aa86929197013c46553738cf21a328bad17508654c0e981915aa6e30a5c40bc8170c414dbe2e68596a6db14d4348536b8c3219041448662902f223c40b528b8e62411c24645b380664a2a2d5c5b30b554da60e8915aa6cf04940b553658a9642368469156a6c74d3c2b651a3a3461eb2931c6970d221d14931536185560ba41b1535f85b20864904535d8f261ef29adc6311fd94d668d18894a6af079c9a8c55126a215b29aac7cf113d4d4e3f18894a6a322543e29150a2b304a48ac534f8f6e227a9a6c7910f461f429a5c2d91e0d4d2616c9094a68f0184914c03124514d1610c8236a68721e444c5341a1e617d299fd08b018d4cf63e28830a30315748c09172a613156c8bf52f58ca60f2a8c0c7990f9a45fe0f880e8a0f71f1486a4f8f803e02da7c5c3b5076208227c3c18d01013d8633c86be9cb700dc2ab84e522a241ec25c4dc78a5603d48ad4dc18e36460247bc7c52611089e11388f71b8e37047b08e5b020a3dd62a390109ec3089c47b804d1b82151c06f8dc701b2041c7ba92851ec23e2c03d92f51f0e0864167849f09fa3e6c7c786730ab245fc7ef530b897221c4439880f0f6e08dc005808e9f174bd47c38037093e37046e3822711ee01347c5806109ca151c94280d901be3d8408382cf1eea0a4c7f182190f5e1eb43c7880910d604941198377261605b299bc5530fc53d1608391ac9b83089c47b81d11e8a4cdc7c3849f1b8e37042b3807b03d613f47cd84d91f1e16dc2ac933b8ce64ce692885faa66f23dc113804d0a8a370c6e0c22711ee371c0268dc11cb601bc0829333835644b2884c7550d2937069998f8b044e44240688dc0a2134ccc01b822711ee3e2c27293230b3201842a384a103a23d140f5804d201a036c7b082cf05de08647ba82931fc61ebc3d988090f22200411981252212083a99ac19502d54cce97a8f86a63f186447051c98356444a7f9cff3046d37061138547006e23dc24f8dc7009a036c0838f751b823d847f1821905a20a4c3d788091b8a08dc7c786191fd937061138547093e18cc6e087af239237162aa924c9b83089c47b86331b8e151c02680db020e3dd42728061006e127c0e88f451b823714047808d05120f6c147819904ba085c7f68f8f0aaa0c0c33988450fc6224c43b886910521e6c26884b9096e0b3409786050b3e0fe2976c7b7011d4b76004808aa4f71fc44109321036d4766026854523b1) (ReplayFast.packedGroup 6 0x16c97c8cc2aa83154457f836d06d655046618111008a402406b8ddf093e1e3c3eb95452a7a3542aa2c36d06ce16840a75541aa823544aa1849f1bbe01440cd95390fba1f6c3d988b5011a13848b1943caa870db41b5878f0fae54e2201c051080555062a88aff06da0dac026953d0806377c24f84e92a7f1e3c9db553d86da0744a9dd2c31ad954e61b683672a6f066c0a44aff95fe36bca9b8cc300b654e41778cf4aa730b3c1b6836906d600c406387c10f721e643c7851b059553ae3cc94eaa13b141c84e553795fe36bc1748d9115fe36bc97c8cf5059e0da41b583670076032c3e087bb101e1e6442b8897047608cc30c828905da3724213842305960b143aa84810a3219b417d83610d1a045c2a18df71bbe5114258856ca1530dac1b390a8a413019c250836d06d64822a1fc36b06ce00ec119517f86d20d9ca9b4aff86020b3c99487990f9a45fca9c805b198600041679329104a1e643e0885506020cac07083230aa248ec6fb8cf515fe50faa9cc2cf26521e643e6855b11f12bfe167836906ce034457f84371b9254de2458422a6530da41b59328a7974f2c2b655358a96139c6aa553385ee036aa98c5a70b8d54be33c86bca0e341c48b6552d8aa21f1494b552ba5ce02daa94c57121160322a93c04b0a1a3f6aa92c03d2475548e2af84d8a87f044ca1f55218a1e5192a8fc53f0af9547688e8092aa37054c016551980f64c3aa8bc54d0ad95456287857aa19f12ac86751098be219b4884469585ea1a52986c1072755429627487e1806e16840cd90a50f6e1f8498650b98a1242e288dc5050c72446a99bc4a1266d544e30c84bca3ab01548ea551180a25442964c0550a064b22a88c5430a0a543e31884c0aa1b17b42a69427904e509aa85c5992a13150c27895078c6212f2a82c55b26592cd60cd8b34a3df150c8f75503809613d425f550190d221cc43687c50f6e2264073808f066a15ba7f9cff309714bb614982d100b600d4976549383e2156ca4952ed811e0fee3d687c50f5e20841fd522da5da21ca360c06f02164eaa21cc43924591aee360852d0d7553fe2a380dea9fb04d40e354fb8e1e0e0aa7ac70729e9057e38e815f22e1520e0ac9482a9f309c435188c8a9ef0f7439854f58e7610643ad54f387be502aa78c3dd0e6553be23d8328a9db0f6439950f7a1ee245aa75c7c1018d53a647586c6a9cf0f5448dc70525151e863d0891b0eb5539637f8730a9c71c2c1c1486590ca1d6a1c0c705070153861f094df8e2e4082a6ed03511dd536e0ac81d8a9b3421c9ca447588ea1afaa6bc3011275419e2a8906722ad44be7fe8fbf225e0b12959c55d256645caa6ac0c71f6b3ed411d46278062016c313808ea9a70f8c38d82510735019603180650fa5534615881189f871ee43e287c10f323f0a92fc55724bd533e42a87bea99b086411954cb8ece1a4aa64c2d9211d531e8078784a907030405e81e0a4170034073495385aa482a4a8c95312a200b29e0c47b278141960899482a003011c8324347868e40040645493a92617eaa62c7cf118d530e1fa947b22524e7aa60c3eb079552fe33993c8a97b0b3c8b9510585ba4412a5dc2191fbd52e601d927ca47b48f444b542d80ba50b2a5bc07b005952d63e288f8a9670744808545d85ba5172a58c19b0526022aa57c55b222152b602782f101bd52ae2458214a73f19cc9cf54a987d60aeaa47c06109ce523aa53c56700f6245426c94a583ca16dc2fd54a3878a0aeaa47d48f017552861f283948f3b1f44387879ca93f0c640839396a93b104c109516187ea19cc8b0549b832a0852879d0f30be1526618c939683db018c0f680e4a92f06ac05c53ab86324eaa87ec01721f952562af84fb00ea136aa49c8c70f9e0392a48c2d924b23f448b6548fa69e023aa46c4e701764d3c89e548b83ce06e2a44c03b290f0b64063548580de1602a41c0451f71520697287c6a8ff004428d947b07ea1fdca3ec799059551ee1fa81ba81c7079c10987fd0ff61fc43e280e3001206daa3cc3e3072951de1c78258a8eb01ec7cd54738f7651c644b946ca8df18f431686faa8db15342b8536d8a464db2a35c36908c62132a34c1f11885519e2b483190d79519629f857aa23714f488d54638ce24782a30c6330a8e0bd47f6525f80ce1f1443a925f01cd517e2a382f701b951762458346a8b3150408a88caa31f01142a2918ea8a700dc27484b6a1c7438c99793c0a74300f425b532d911a1f1494881f100b24cb26aac06109a1021604285531e550eb69df84b6810b1534796808509f614fc1d645798c0615fa1d6c55b1d8a1534796810d28b102162ad8ec500f615347968549010a0eb47428541021213dc26c85c90af10eb60428e310062514c8b140859c62156c762807b0a9a3cb4a2e8109021e3a1478c91570f7e200441385f10eaa517c79383ad0426455c3df8801042a209c2f887550f8220e42ad8ec50a9207940f581ef03e6040c17d8085251a02241a082cf05be3c3c304c6330d1d02168ab87bf104e17b42cd84b101090eb624086030f19021630c91570f7e209c2f685f10e121d5440087bd0f621f0441c80310a92145c6a88d55042a067c9d0828f0526021442183ad119a04c43c986090c414e8601893a1059e1a3aa2fc54d1e5a14f42a488eca8bb15242a68f2d09ee5174793853d0af5)))) (q (q (ReplayFast.packedGroup 6 0x35466a894469f6b0da41b38363086210fc5844d518c3206a428f836906d618cc90491d31f6a0a86037810b20060bec150867318ff0b343cc87c1275d0a86085806f01fa1b041b28c7f1aa20a846b64fb586d60d9c01e8d0505b23ed49d7556d8216400a828c51920a13fce0218ff2a05f0f44817535f80764d7a8acc55722b14e3e1ec938ea39700dc8e543fb85a20feaa73c33f29cd4ace18692b2a9870b4ca6154698ab651a29cec54b273946262749188aad71534409521585aa48522c4c4a10b110ffe28983fea15300d4854547f802651faa99c7010e614a8e01992a2a74b11ec9d251b585d246d2306c4a50c1904c61b681308f570db43d547a386da1e8a424c4a3109145ae020916aa9c3151ca99438187a60e029c4c54127114e662329398a29f15a48a74dc380aa370aa42c10d290950f621f94e0a7e70144a1e44c58a8a13129c8c3e527e519fe38b93908c5319fc3144d29800e34a2ab4c52d0d25559e1b4836b2acb19cc165556386d60d9c16c94d4aac30bb4a23555fa4de3ef40de46ab807a1aaa849d0930add5576339954caab7031caaccfd10595424e84984b8a8fb1f04339947caa7313e4a9c5181861a4602aabc55f24f9555631995538a2a19aaaa8c6730f32553257fc03d15fd553e336954d86d20dac16d82caaa7f060c104553d901e4baaa9cc55f28c949f608b94648d5749f416f87c1101e55220d4c1a9000e157424f93af03e21ee43e2888d0fc603a435585fea6671ee444685fea0d71a942ff50518d3e1aaca36906b0bfd350e25885ec99774ebc3dc87bb0f861f1444b857103e2224c34f80e898fb0b648c2479b808e4cca0d4ccbb0f36414428991d321da158424f8cf5275e01643e087bf10ae209c59e8d431aca011c4689539035236ec8bf8da307ff045c7ed41a9967a31f40e983ff035154e615292ac87ff04d402381a307fd06a60e9836503520f2c33f864b00290ffe8b18166835304d4023836506d20d9c0d483cb07fe07345d885e70bca0e4437d479b807a127c1b6836b2a72019c2ab878f0f261ee43e480c71f9a0dac24f836d0f360afc4495539893e54e4659805b19e954e665d850f2a9a3e6a8bfc2e122fd32eea9c953f2a7a43b465d8b3d1a8532ee65d954d893e550e02c8cf4aa7f154401e849f06da0dac03384e32a7d32eea9e80471976030c07081ab255a4b04059553daa7232ec01e849f06da0dacaa1878f2a7a47eaaa5c4e92a2d550e02c806700b63e6c659553d8aa2127c1b6836b0f261f2407382bf108d54e665d849f19ea01640338f9b1bcd474e9d7907523a5540e43693299132545a65dc4e1093e4ca467a93af00b61eec65d9477912e545a994d05109c24ebc3dd8897281e13fc6f351d386da0da40dd5051893e019c67ac36d06d600f4aa54015a0a21ae2003c0071bee474c6ef849f002a33d401e836d06d64ebc3dc878f00ce37bc2af805b198613ec3e0879928ca045c9948daea3a7474c66180071bee141c29e80152a0633d28e9c01519ea51dc8e98d50a8ef005467a803100b6001c6fb853d06da0dac02a91570f721e3c2508dc31bdd474e01895390fba1efc8504aff85c6474caa44007800e005467a953d002a33d457f8ddf21da354401e849f2a8636bc1b6836b28ee552e3c7953b8f724ebaa3bc05900ce016c6f78cc305524d7627f92aca1db00f41b6836721421684876528180a651da904c03d2502428257fc01519ea0db41b392091b222bfc6a8803921421ef43ed814f0b3247ba904c007002a0b6467a4aff800e005467a8aff05b6372257fc55115fe005467a95431b5e001c9048cc300b600c41b6935d03a654ea9aec38f06da0dac1b380c5131e4d72a9ec2d91b21482615482db1b920e3c31f825a800f005467a855106d20dac904866d05961e643e080c7000e204a904c01519ea2bfca9e87b92412552aa9ec0152a7a33d2904c01519ea15441b6836b0a3e150c6ef849f007a48243c78def00b6330c27f932caa971f0440786910c3255248da8d90aa930dac1b3803b0475551630c836b06ce00f411d86331b21540e0259503097d550e00a8cf52a861f043cc932985aa4ca2aa1c01519ea0b54a9ed16d1aa2005467a80c7216e00f466191b31bbd540e1b683670b3216bc6a890a1007243b687687bc9e3f127c839401595fe00546a8804d29fe00546a8953d1b5e0da41b381d703a237246b6848b29161fdc42b82d30845005600a8033007e01046618d911bbe145e2859242802b550c28b8df70aa254f457f80e1002a377c8048121002a377c2a2836d06d60d9c02295031bde12843c787d7112a053c78f856c802b0db41b5849f2a8a1f7400a550386da0d9c2a295030b3255040a7554380b6330caa1914d1bbd550e2d095452a831f6c45a85eca8af0114a7f4517aa7a36bc57f836d06d641942a08cc300b600cc28b840301be377c027849f1b221e3c0cd82930f5a022a28bcaff20ca330c019805b2a7a36bc1b6836906ce550c24f85170942377c6f7805128ae16640a792a303361f7c3eb87dd1ada215c3e287b303aa039c0458dc906660cb4211553d95fe54f46fb9065022a330c7dc900900b600bc0268ddf1aa2127caa1553d95fe5504000802f2a923544a9e840301ae377c0888037198554f62a8953caa9300cc01f8041198636446ef81112a8f15144655541aa82) (q (ReplayFast.packedGroup 6 0x48f2355c36906d60b14aac857103ca51021ffc0f5059e00f406387bb112e1f043cc880f00da0dac17991d30d560ffc6b4939d1fbe42a46b28d6d167a3252355d0ed01ea0bcc167803d018e1f043cc880f06d20dac1b386ab1a9236240e982c5287e0ccc19a8bb9178e10ac5e846ab807a031c3dd88972a9648f401e80c70f76225c1b587c10f32203c1b483671fbe0b1419a86ab04663262355c36b06ce0cd41198d91273a2cf46c1406d81ea0b3c0d483a706da0e941d1836906d600f424f80c70f821ee43dd87990f1e225c0368d5d05da0ba445791d32a9a55741628d690a320c449ce941f0f4e20b2036c0f5059e00f406387bb112e1aac0368da91b2a4e74aa5803d093e0dac1b687b90f1e1f043cc80f5059e06a41d383a507460da43d3882d2aba0c44162406d8d5606a407a82cf007a031c3e0849f06d60db43dc878f00b21eec44b87bf104e22343cc82e9115e01b4a81954d063215a433c8fad0d7e1464653c1e505431dac2ff406d80da0a84274856d0a325532150cc9915fe350ca8b406d80b202fc1d3839f074a1b3c061808302160a84294806d0e622b240f18135008e00b4a8b84e11fb901b647f939d00d922be01e80c70f76225c3e0879906d20dac1138d7505961b0428c941f194d1aae07a82cf007a031c3dd88970f821e641b4836b05da36a49ce82cb058a559c6d1866d05f636bc2b390b284731664a2240f5835208e407a8d092aea343c1b391d321da340467e81d305aa22bc5c1838f1a0a1aac6abc6190d1d1b5606594cf08450ffe8e98d5684730ffc29f856304721b5430c928d09c233d630185768dab14fc348866d2aa108e607a823907fe36549d787c10f32553c36a8ca18a7e1a4211cd4470c3203d404395250f7e209c1ff853f0be21d549c19550810f0dac1b3803d093e357469b93af026a074c67a928d0f821ef4407886d097616640438239247235ba043c4e100b20a2404392ad19414a8609a81d32473014c1c7816c915f0da41b38b83086a2e123cbc10d22251b6e2f392388c0300f425c88730f8648ea1ffd54301ea1804abc93af0f82215c36a917f07fd1b5630c8d9515fe18cc6b74601aa86103430083ff23a635a21ffc619251a127c67a81a9074e0e9427484e30f4e245c36a86cf0eb60ffa300d5430c3203d41b386011b521aac8768d891a920e3c0e982d51705180630c80f503521b6c1d3836d0daa0e941d1836906d600f424f92a12a4a1f043dc87bd101e1e64446878f10da016425c84e909c61e9c3cb8923115e16f416a95511fbe0b1428c954505f615a408181e50ee21802950c03d1a6e4ebc09a81d30f7a4a3443684e9097632842cc92a0aab30da41b58fdf058a55646e455799b5255de1139575a75e533c8bf555985f63eb269bd0ed1a6d35768e98d5caaa30da41b5803d05aa556491d523d807a48f4a3655438d1e1d541ffcff9275d03d607a81a92a86343caa883ff1a4214fc348861915fe18cc6825551807a19b416d94eb2a990ffe0d480f507fe322427495512ac7186494655518d1e1d540d480f52a86343c1b48367007a03143e088572aed550e07a81a9007a511c30c86332ac63412a33d3bb01894d8600e802b04b1407609a81ce98ff1c6c8104b1980ee03f256fd1df0205205e22781c108ad0d96395866281f30bec16240f581f20d9407a946706560e7c1d286cf0db20da463f82250c660aac347835d062a22f45768adf1632205c80e4c7f807a554207cc0f501f218cc9b082ab0d1e10fc12d40f986ca03d4a3383ff093e03e467a805901f603f417d856318fd03e607a80f9036b125c1af40f981ea03e4a9080f701f20c540f2836501ea1d9c24b868f06c6196c32f84db0f0a06d439481fd1f3d519e18c85690cf24f7c9d586bf06ba04040c6847f1f3d03d607a810f07fe519c319868f0eaa55d41b48367007a540c06287c10f32215caa195771b9155d6319868f05560c642b486792ab71afc3be835aa8cf03d401e94672aa335d416d80c72aea1f04aa88d909aeb0da41b5803d1b9235d433982d92ab5550e2a7957b2aba329aa33c49f0632550c33c94670ca2193c2b483190d7e4f7c087847f03ca0d940da81fd1f3e55e2a25c64f28cd03d6abf80f5093e33d402c81030a3e14b4a6540f581da03d4abf8767092e1a3c1ad865f0546196c3c284db0e52512aaa1d5431f59512e087836503ca11fc0da81fd289506d61b68369007a03143dc87bb1f7e225c0da8d69273a3592abfc10f07fe0bec18c8c7f2afb18cca234c7f807a31fc06287c1101e1e64abe87670d1e186494684e919320b64aa4557d9b120b64ab34c7f86d20dac6c882d918fe4ebaabdc4e9211955e6807835aaa0700f41138df705b653acaae535d89260d8a889c5631fa3144ca324d518346444a63fcfd105890ffe1ff81a92af20ffc6a882a10a5a1a4c085836906ce0adc8da835d06c60c54a1e88bd16110ffe6a88c7f07fd49f6a8184b887ff06a48768cfd008e127c15b93af19ea1eec02c889707fe34849ce935d1a353ed6288927c98ff042c1b4836b056e3ed41ae869305f619b463f4d518352147c6a882a12af3343c01e80c50f82215c0d495751a0a0da41b386330d1e1d54abbc2db084d55d601e80c50f82215c1b4836705c62bfc21395738c3255c63aa868e854343b48e9836906d60a82ab7c38f04b5) (ReplayFast.packedGroup 6 0x4c444555d589ca44f2a92d525011942fe02990beaba7154c6aa55d18f7a21b48b555cfa266429aa26d44d251d5736256821f0059572e2e385deab930dbc0b555c7833a0852ae2cd8b1b1e44aa1c3c3870795570e9568f28ab834284adfc7bf104e34da96fd2df02d556f6446889725de51b2addc91d0ee111de23b923a8f0f1d543c355b9911a529a23bc4770f81109e2f184270cd556dea3b923aab6b0b54ad9c03d28ee031aad8c54d211956be1f083caab5b16d42ef55ab843a087c32b55a9856219aaad3d12b01713f2e0248fcaa8ef1eeca3b55a580f6159c26d95a3a72e0a0c357522b893e48aaad0c00f2309567e906959d874e21a2acdc5b1072605aaaccc6b70cc54ef669b93bd20fd565e2cc9452ab2b0a248a1559383ca2452ac8c86924193e7603d8f9d272d563e18191878ce6461a1c4c38907d948ae906922b10d1518e3379462ab1b04cc016558baa323daaac4c3e90361561e8bf87fd0fe255d2874c1eb21d142a624f87e2a037483480d90a8ab0b13f4a535583811a023c0ca82892831216642c8428ab0348342d093be8e9f1d3c204557f893e55e61d38894aaef07ac2ff557587ea0e8a0a2c145046555b60f285feaad30df4119556789fa1362aaec5b71ad9556624f83a6aaa319d4aa7c67723c155161fa8bbea1c7438c10954bfa83652fc44b552b89160d1618182d3068954960a1878e91bb074446e5503893e4d4aa67d5191d2930de2b38c369f3b159c35782831f3923364668620a90b1c347d2cfa51192235c4665335841e049499a46678a2a199aa3ec105289701bc3cd5251a4a235b2a1fc44704bd415e024851520ad4c561e09314a7c711c4220849aa7af145415890e0a25b0114082806f22594f1609c802ca73f0dbc1b9825ea7070dd41b7816b1a714cfe00181b6a5eb145487050b5a16a0d0a96cc6a90bfd4afe0eb80d6899b08c481d41a3808e068c099816685ff16dc2ef42fd8bbe190426642ad890e07cc1094197893e4d4ca8b417f855a0a741e5412785fa0bfc3e84069824e01a40cb85bb02fd491628a92aca47b074c0e652398ed61e1290ec31d23a71454a955183834604cc0c941c5831207128bfc1eb21bd45be44e847791c611da876c50111a24bd426d44778ce611da871c1e522dd1e1e87190a708e211fc3c350e388fa11bc3c350b3a16633042728deca16713a42718cb897a3159c5e850a9806e066c094921c9167085445985f48d630c0c358509f871e113a838c00f029d40762cc812525c53f767df91fe9fb70c6c9734dc9854a19443344dafa66e36462d091829b13122c1be842884c70a7c1314d838272073a6bac599032a177a143c651050d1fbe0cd91ff02521fba6b7c2d307ea4e7c89483a29adb07ac2fd4d69a39e47fa6b2c13503a2059a6aec13503a64f5a69bc5a10bd91abe48a93c5272d11de18186ae838b11dc0e282049a4301bc082804521c5346e0e894fc9a1f19e4a25435f817e01bc02490aa84af0c54080847106bd091e12b82469a13096c82683629a0b00649224d018352073409d926499fb01bcab64c9583c640740ef4c8985b2362a636c5230a6a1a4a5e8c72b0e5a01ec26f4aff807a0fd4a3e80ca91df0b6416d8f6291ab153c2a58e66915f0b646c9482fa0e24832416d33f0add207639584de8f53086496c47a78a3e55a236cc55527651b3e09a92bf22b51aae71791ff1c79110e2a687e2884f0654144809287ff39a41d3c67324450e960cd85b3001205221d1c1eb03710e7e037810b008e3f6a165c36f06e211520d4c37506e2073207ac0fd03fa4512043c5130cd501b6043806d01ea0b3c0d4836906d60d9c01e9575018e343c3e087bb05e6203c3cc88971a0a50fcaa482cb058a559c85483350c32146433683331a52322459e8d1b0542348429f868d0886112463642a189c615ba043c06d035234240438d210a7e03d41748d0505da343c167836906d60d9c01e80cb15fe1f0430c879910ae0b2c21382458cda47f2043c1a900da03d468482e91a0a0bb468782cf074e0e7c1b683a507461b3c36c836906d60d9c01e849f018e2bfc3e087b90f761e643c7889705960b14ab380870a320c44258856f105e23bc36340f989c64f8a043c03d018e1ef443687c1101e41f4a2984bb09c61ea440e88d5053208cc310406d810e00f424f836b06da03d416780c70f721e3c02c888d0f82215c3cc806d0ac60da407c95511fbe0b1428c866d05f6040c0f2917f048a372207cc087007a127c1b5836d01ea0b3c06387b90f1e01643df8801111a1f043cc880f00da158c1b482f32aa23f7c16285190cda0beca42810303ca0bec07c90a91b22091615086be81f33264a1f83330425021e01e849f06d60db407a82cf018e1ee43c780590f82215c3cc806d0a7e158c05f836906ce030c04383ff084e1d5407c8d3705f2553c029955d058a36bc17d86bf0d1a23cc3b9824504aa101450c909f1ab903e601e849f06d60db407a82cf018e1ee43c780590f821e641b4810f01f216021ffc03d093e0dac1b680f5059e031c3dc878f00b23654174810f275635d2043c03d06d603d416780c70f821e64036853f06d20bb40438619059619b43b3868c80db01b41ff9577007a127c1b5836d01ea0b3c06387b90f1e01643dd88970f7e20043e088570f320da41b39551058a14643558423066e))) (q (ReplayFast.packedGroup 6 0x1c5c8bb4d519aa2495a0ecc1c303b1555e63f94df0d1d49c6176962aa28b175c058508ba1164e720dac2ed036922be0c18204873f14541cf462783c607321cfc10b056e02e41cf8fd5115e00f43138313062a589c973836f0cd6186425c88730f8642849388d308c4f042c15b88af007a0d741678626915f138468488ae9a674b9c14480b89a13042c644c56328c922beaab810b09c20adc05c839f1faa127c03786c1035e069c6848bd10ace2454af0914503ca16dc2e782ed0cd618646448af5115e153c99d4c89991234ca814c6e92051560e9dd80c6aac7589c307555789c2042c15b80b9073e34242b395e10b9e030c0f18ac4aa870adcb1386c12a85342615b84e12c4e042c3608d09059e0d74aa1c3130c1d3426270839f021601bc15b80b9032a00f436081af034e342407d836103ca120406595238f7e388e40082109a131384b138313062a0f2c37b8fa90cca186468484e31a6757446a54d09aba23512153c44702d50a6e153829b0795340617681e2992313ecaab4c3180ea13eca914085a016021260fc51525ce02e2313d655018d10d660f822f1861109e1748d0883d30bb4aa14085a4e6109c313853f03d200f404280c70f7a21b425c8619061e57b4718850f0ac23fb4a3283552c410c3e01e9423018d0216213862703d2021418786332b050c3e649853f2cd20b3c9b6868f1fda1a443b48e3105b215741868e2519220aac12d87c7089610d40748d0103ce388a042c4270c4e558c16781e905b214fc7f6868f00da00f4195830f0556096c826835b05f603143dc87c521864344042430f9a663c3c1879156ab070b64712534b85b64d2a213c62703d200f4ac180c720fa1ef42cc87b110da12e430c84272c45560eac1863324e6598aac1d27305b6558475e46278c4e07a4ad995f72c72189cac15639ab66189c0f49638ab67189cad9562586fa0e92afcc2db2c7d189e93986269a130aac3198d090c114dce1d993728c4f599c0f496251c5e156c6a6806d0c4d553e15595f88c4f00f43134c91992201b401e849f10d612e425b870d0b36211430382d92a9d57e6319860904b634149b695f8acd30b6c714566783d23844ad88ec2acc70b6475c56558f7a21b4b1b84b8ac2b0b6c1135477a8ee4282935c55f2c291d960f3876483d307a4805d655201507a6b2a803d03d249ac287853f007a031c3df88272cc658841aa94650a5a5996b22868cacc714fc8ef88ecacc314fcb0bc55f11d958462cc945b8a1e516a9b9c3b1065107a60f49655007a5894ac180c7251a1f043dc87bf0c321e643e288272ae20ba472492591cd219e49b99610aae31864ab85583a16e508e3dc87c525894dceaf2834922a507a6b2a900b03d1068e02381a302da0dd41e5500b807a031c3de886d0972186415b9552890b0bb4347876924c507a6b2a81e90a7e00f424f80c70f721ef43df886d104e12e430c96170be20e9c3aa93731c4107a6b2a806d027e00f424f80c30656031c83e87c10f721ef42cc88571f7e1ec443684b90c321c3408d96612b66387c6928ef700c244f42cd808d05120f6c0cc9663044e508c1748edb0c360864117828d26be07a43d181310fa2222c2428757085107a601e8aff2bc60fd480581e90371508e30c82892cc6089c34783630eaa1204214942306ee560c76d566385da1a3c55a844506c5598601e849f2b66349c69184fd2c16579c77d565f8972597630c956082f305e4098565b9a3a347c37d51438c32450ab2cc2b72c6157b633995ecacaf1ec42135655859e550e94686192a854dee9b6937aaca706ac6ae56518a021362b27c1ab02c9593602c9244ac9743f4aec564985b23b6a9dcc6332be5189e94680c50c4e1eec11693b8aae355c42f856478c32511ab22c7550be1590e2f29058ac831d7437d563f85b2390ab1ec2ab2c7718cc12d558d842e5632b1cc82f1d8558de30c9552ac6b589c039860eac6711cc35f54978a2a525ab18c075248957261ba95c8ac5f042ca25562d83a6456aaf6c03d2bd958ae24b8362a393042c8e456298a2a3f5212cc36f06e60962b13c72b0cd15896a07908ba1164ebab11c82f1c215886287866aa73f043cb0e50d79f3e0d72010c053273e008403b90d6ac3f3e7c335561d8a1e15e2b0dc4f90abe15ea213c50f084d58662cc8426ac2f00f406387bd0f62143c83e85990f2a186421355af86de56bab0ac4f90aed0a1e03c8286ac27125c1ad5611a53e3992b07c183036158362f4853aac170e9c8fd560985560d8ab03c755089d50a61ee9428ac0b0efc32b55d1aba245b2b01c7c3216d58067e190b690df21bc3ee8150abff0df45c155fd80ea1372afdc7290d7557e621a81cca7731ebc3e393b8abef20bc71755f590420b1aaf9c2e52add49ae30c926aabe31ca43c5430f8aba016c3dc87bd0f8a1ec407280e7061e0232af3c5650c9e57a49ec95e71f3d57be2db85f8abdb1574186890f921e031a9d8c6db039d15be9d8856eabd718dc38b825aabd3193c33455e7862e1ddc35d430f82ea119c1878840abcb193c33155e387ea44bc8fd457d8a5214842be55e180f6136299ad28f03d64cd2aefc5a11c6157763aa878d090208526aec38f1ab9183610d860c884f180c2134393872616c438f551d85265474a5c55db87ea44baaecc1ab20ad10c6236843111795656aca8342abaf) (q (ReplayFast.packedGroup 6 0x321c263869903c6381c1be85430a1218c497b95070b4e16b4931967b8cd60d5455c56798c625582b3bc03b018a1eec44b85550ada138401d80c50f7e209c2a184c70d3218c497b85990cd6198415186570cf6597e92d868caa0f0e741ca83e30cc61b8c1d9865687ff41cc1ff810b198232f4a75c5430c624bdc2d3848487ff042c1ff8e0ca5ef150c2849506a0e7042c97b8e451ece3c248398e92a5ef45742aa92f700c259cc273937b1cfe066ca18537b89ce155484652f782163824b1f8e2aa0e7139c9a34fcf89ca4d1a048d67303d2041c0488847809a05262a392f68123211c27281070a8e0bbc06e80db0032005cb3b81d51f9e018427280430aaa12840488d4b0ce621143f1887710d21b6425c84b70b6e18642cc937b0dca1212048c043033604a410c878f0f5a1f5c4348091029208bc25c4fcfa63a3c02437c2d729d5211e083810b0a8e0bbc33980db009a36bc71741e9ace607a44378fcf0f46139402184a1074e21a4b2f47a3844e04fc2aa84a11faa19ccb3a87ad10d21e8c1fa889310524afa3d1ccf119da139402182190ce601842aa84a1011a023c0cf8199051a211c27284b70b3619cc030855509421e4c3d1918506161f427e7c06d00c2139409f80430aaa12848ab87b90f7a4a348398875111a1ec430e861b0b363554046808f0e4a42a43548199045219c43c786dd2aee1eaa437c043021638342aa84a11f9d0ffe113940d07ef1ee4250869907fd07a6b39967907ee13940f487e11d0507a627281e887ef089c272804307ee3a0c0cd837d0b4221bc9065679821638bc70685a12cf20b64b2e95d0acf338341138aff9fee50321fbc22705ae086403084e5094201b49af90b715fe4a3483993470b0e1f043dc861d0c3635343cc8875257e1b641fb817b2bad59ce250810b1cc2018401a9673020e151c17780dd01b6086400b804d1e4a59dc0ea8f4b02521e4c3f991feacef086411382d72ce12aa657594a1155159c6339855509420acc8c2875505f659c2b3ac4a1074d59ce0858e611d5e1284b179156ace31e9c801566f87ea3d2ab36c37d157252845535629826a48f2a75c3f5257d342632082890cd1307e2a095148d83473c83f429787ba0a5a159c3a7116217c2108c7170739042eb148211183e1b041598de5021601bca934c1f821601bca9382110566342460f8ce29a1308441598d091bba2f446ea85551b0200ec15b94eb0e5615b467ec4e10cd10846159806f0d8202fc67e82112cce3782b35c4e1294d59a60e8917cabc357848ff5663901208eaa75c8970f76521a67ec2b300de042c05f82112cce35f467e8dd109524e5c85582fb005e0114a758ce099fb0acc05f806f2cce35f408584a10aaa598c02390ab215a14a467e82fb0ce60864b348ce101b60b3c8c2566985f635f401d94eb85b253aab33c4a7009642aab31c2b31a7e58fc97c8ce0acab14ac0e7563f89424284b17c3a70f7158ae8b08894888707ac2ac944d018a00443dc87bb111a110c44b85ff0d3a51b2afbc50b2001503601d940c842358bc10853538ce64d4a63ec673043231f2af0cd6d0ff2231aa91d06b058d53ae33994eb232953564f4822f13ed084660f8210a6bb00fc9a5c37d02914bd617d87a8a57f0864ab2525786fa08ea108c2b724ae042c03795270566457428a80b9032a4b9c18980fb06ba0d840f282cf05da1204aa986190422548c06390a126954726176935ca2bb3ed473f803f1d253ed601d80391e11084673f8e931d4a08641be8211047620243fe4e2386fa5352668c2eb257d307e15b92f4892718648ef439f99a2333c1e542b3856e47247118fb50926388c67e831500de042c07e92f9073e307c15482b319b2335407a915caa87012412c515d873e127c36082050306457473d8e991d2e3a1c2a695f6983f124c7118cfd062a0c4c97c839f0216109c66c8cd5183d444e16b8ea69fab0b5c11345738fe222fc2ff449382160adc2b982cf06c6444c71192f9073e127c03786c11faa3a0c75b8cf319de0b5c3398227092603d474685591ad14cee16b8cdc9fab0adc037810b1c4603f40f28cfd062a0c4c97c839f093e1b042a68fd517a2140405c95e125ce16dc99d8cf69fab388c67e85152a85388e2b9810b0ace1b0416782b706ba477c3128fa9191314543344573ac5e042c2b984e1191215cc2708e2319fa0c5418982fb1faa4be41cf806f02161b0415b9627017202d4973802f19aa333467b866b0f52168430c88232b3f21b425d4e238ae613847ea92f9073e127c08586c10ace461cacf82b72c4e02e492b86731c460bec18987a925ce1e64ab58cee9c470e7c97c857309c23f542b391870432042c03782b7016a006405c81a7032a495c360959f0a5603ec1ae836103ca0814176848103c607341f795651c462092b11c7dd1019567e75b84e31d69461e74b84e31d2915ce08591130216109c1cf92f92c464be41cf86c10ae633f417d962b2b3e153c8c34573873e4be4acf86c12c5615242b982fb230f127c8c356398ce64612acfd31d1d0515ce037810b01f60794360839f25f258ac2b38549093e567c74082190ce64cdc9e48895230a22fc8358572ab3f1b041cf92f92c56127cacf562ba63a3a12b11d31d1cf557de3398d68ab67528405c525780de042c18a80fb08e20d82684c5131a1145de1f6839d0dc2) (ReplayFast.packedGroup 6 0xdd458785a11b3a599c025850b00de12fc1048523039d2c5e09f9083075e0ef41b78aad0baa06c458785a11b3a599c02c806f16234ac46854ad387720ef41b78d5f040a07ac5694aaf969e2abc1dc83af093610341b8836f162e2c4458f8b2f0e761c2c3ad891712060dbc588931916592c7e2228ac4955f2abc5a78b5b1b2e2c7c5e78767165d2f3e1b78b11079a0dc458b845b158a231442ec70b0e76218442e883f109e0e0c1fe813f0366076a557caaf1b2e0ee41d7849b16b72d3c1b8836f162e2c442078b1e96ab0dc41b78b2b95762ae42078abc955f2d3c55781d71ee92abe5a786e70df234e45578b551b3a16d42d08b2a96ab420c1b98375094e45f4028802d03aa01646af812900de342c2a892c2955f34e45a783af077a328c0d8819b155d2d3e841856b075e0dcc1de837106ea2f3c6118c330242328c6328d39036242940cd8d9d16b62cfc4b9805101a200b45a780ef057a2d52632c1d7009a310617b94fe98670dbc1ba80451866075cb274c33820a342c2a88045210634e46198059013601d46d293cd1b3a151496d4c3b82524b0a619cd390dce1be4b3390ab1b3a16d42d08a669847420c2b586e706e61be41b78375023e336c091806f2cce36748458da509520d7c0168d71008e029469c85b50b424824639822f18452f3e6cb83b9075e126c841856b06e20dbc6198c6b18ea292420a8bcf2d023102619c37306e20dbc1ba8c3318ca28d420d8bc318760344b48c1e3023e048c023806f005930ce1b7840f082230cc5da8a212d03034408f812303c601bc02390aaace3328c3618cc4acbb059c1f2816cac170bb415586330c12112c12d55f38c6619aaad5c7fb041d4ee67df922300224a3a91ec135080248f29b1c34b214d427e172909ea3cf42843df880123cd4a0e38d86faa04b083c2fd888d0ff535a644b8847a18234da1fbc75f247217e20cbc013244502464238197239e02420cbc1970122131c0858d69064a0fdc271928326c60b648125363821656aa941c4a12c5e03221fbc4c70216065c6b4832501224d8c730803d07ee0b6c94143f78216065c1fb80ca9ad3065c2aa810b277235a4af98e091c8a00ec9bf55f3832e4d4c9dc55aba4060b6c72b53b9812212840858e0d26c6398401e82ab27725a02acec2db2c1548be319867b04ba08749174197908e065aaa6c04d26f7041c0a444c38a12130a96cc2d72329065eb4b8196a3ab139c846430b89c24b2a0cbc091032e0c2c9bd91cf8a86476a185c6990656089402991cf23aa0c2c941d203044d475617484c709c20aac319825d2b5619928e7ceaf108318fc1f8c54323a90c2e33980610aaa00c416d90b70f821ee43de879910ea1ec4aa68d55011a1c94322819910820c2c1f882c88f4707ac96c419781221e8c0cb8cd1820e07a60268cd0832f065c0f45155acba49f20f4c7a30ce612bc04885550942473c8aa81e91d2d480e15593b8a39f00dc27284a1055657cc30c959d097145568aa91568f471e8c423c107108e02423d1c0911ad2065c339855509421e8cb0a9155216d1e8e3d18e96832f19cc2728555032d35a617484a105661d543044c9387ea0ffe8e783a28123324c04883ff020e042cb4896972d3235a49018e2a9ad3042c083855509420bbc80485470ce6086494180db002e59c416b8e571ad2075471c5699a4063912b4bc55509ce5a242b6569589c64c72b48d35301214dae01b936aaa0715b43399502ad13225c6e2c4a11b895a1e17782d715d558fe03084e72d11024664983ff2c7e353c78680912ce7041c901563f99260ffc08396732c7e480c9b1563f99260ffc08384e52c7d59ce64983ff020e4c74b1fd20326f5567e2cc850927e54deeb398f66a6c7042c7248cc10121324e1ff8639820e40321ffcc930c723a0c0858e0d07fe4c1475743ffad0e0ffa8e3d59f0f7918e631c85550ce612848aa93ae8c730ffc649810b0c725a1c730463987fe0aac64991c709c258fc79286390cd54d1e2709240a38f0ffc1558c93268e471c7924c9399264d4e2aa84a126a64e72649cc9307fe4d8c08596871c114d8e64983ff09ce0184155855505d218cc12d836506de5a4c73f93630b65324e1ff937b02165a446498e2b191e5a4e1748bb6ad231554b47d0a10f76225cb46c2ab0c6619ac270856cad0f0aac8e3c6391f9f142433543ff82160ffc8e396871e1a39247e78e96ad0f042c271908b1c0639ec0309688a38f0ffc257810b238e02446608d4f1f9e33ca8e3d1c707fe138c2aa810b2d0e010c9b5568b80c2138cb44d0730b655a1e9e58dfea6d7138ca8b932980c2138c44b8895113221ac43a87b1097254d49b5808ea38f0ffc16c84e30aaa4242839c7b126510ffe83983ff238e3a5c786810b1c9200cc6c58d8f094253acb40d6152c15471e08591c71c06389401c9507acfa03128e3c4e700c24dec73d819b0066541c0464bb7a38e4bda1ffd07307fe5a045db56858a121992b40c03509ce01842849507011e0a24318866aaa0f139c2aa9362976f41cc263968119e633bca758bb697770e9c4584bb982060d3c07e4bb79d06089c1be81e30d320caca838bbb17721b3431888e9176e5a0e48186968ae707ac2b991fead030ffc839967fa2ae59f63df88272cef458c97b5507873a1c6ca8343ffa0e60ffc0859677190e320ca758dff1906))))) (q (q (q (ReplayFast.packedGroup 6 0x42342708bce96b333142218c82967715341cf954d0216131c59d81eb16b2320c8458cad16b61ff444b820f2a2e06542d78bbe96b71eec8608f7496b3131c2a684e72a2e423444a887518e52cee66791d5192d2ab62a6836f196a339c6b3908d22ae13a43dc87bf1ba23efc40080550b5e4cd21cfc3b9077a081408583af03620e7c6478c9703d647fc09490770fea4b8c641889b0b32041ca8b8915177d0e7e08583bd075e06c41dc82050ad60e7c0838aad229e2454a8b889711321fc43d88b3b1aa602446a24b3b8b6647fc0308d66873f042c1de83af036215341b8836f03b60e7c3fe8897117e545c27084e716b207ac6678d2f16c2066c6b082151672103c59d439f87760ee41d783bd0f761fc45e9839f23fe33321d2c0a70216308ca8b8897112a226444f87bb218202543d888051b2e2f4c7fd9025199a00cc0cd85b31fa60e942f8821500c2079420e875519ce2d6c66e5025a182042c3dd8bd31ff6025408381490a8e0bbc8068017005e014406e93ab03aa409424f931d074e354a812cd7d1a7e58946db4ffb8216323c641931d195a567c2f64d97814e308ca8b889721821eec0858d971eea55346414f75a75e03242f68cad05b216648f78c9a9b2f029c6119517112a21d42a6908d186631cc0838c7583a23dd2639c56b19ce0244a9a8cf70c8231ae18c85692a5d30cea8b8895017e0dcc1ba84a900f600b402a804d19c2127c27e9475074e33da611c54d017e0dcc1b8837509c2308c61984e709d231ac254807b005a01540268ce1179e455c0f287bf039e245485388270a4614d41a593750be131ae9658dd09867308c270810b186632d427192cb195930ce270854d017e0dcc1ba84a9284a01ec2db802d00aa01346568c83093e4ebca3a87b90f7656f46624c2389c2153408580bf075e0dcc1de83750362308c0838aad191e30cc254807b294e00b445f8051218234dc6564c338216041c2a680bf0ad632d4250809109c633145df8cad229e15a42cc84a70a8a45f40e185ed0a764de44584aad820e13842a6836f09ce13a46198d451ba2066caa39009155a3614175837d1b7930ce05f837306ea12a403d94a7122a00b446381e500a220147e98d3e984713842a6810b06e20dd46118c83199a139c274819b19ce3384a1285b7204a07940e78915214e18c41a5936c9847042c1de83af036213842a6837106ea2d840f181c7035207942988bcf17a61efc41385ed0b322efa5e9d0a122ae323a5e7c0bf06e60dd4a12807b0b6e00b42fd802f227e22fa5b0c10b077a0ebc0d884e10a9a2d8464790a1279e1ee43df8599111a209c2f88755177e5094a528b5a977f138437c83bd2b952d8608583bd075e06c4270854d0df2455c27387b90f7e223440088270bda17c42cc875516b20794ae58b5b86e20dbc48a90a706960d442274b598bf63f4c2db94251a892c4644d9516961b00e49bf40a7a10615345868d391622328c0538cdb21421ee43df87bb1f7e209c44b91ff2a2e357c2708b5900de599c69b8d9c96b31f141dc83bd06e20dd4685820903e2073c86a852b265a3692053c0a721062c446518045169e36945868d3900de599cb4a8d9c814f420c5888ca3008a2d3c6d28b0d1a72029c68581f100ce43543e390c12562051c2f64b4f86e60dd4254918c96232c3469c908306e60dd40cd8b4f09ce13a46d28d9d09522d64028802d00b201ec5884b59961a34e45a784e71b4a066c041856b19b6048c85087bf1002083c0f281f1122a342a5a7d31d1b3a2d3ca3b8cda969f129c0cd803321060dcc1ba8051005a0164839808c961b15340539083161a12a45968ca3169e42ac017804d00a6015466d8d711b3a13a4848823124f92d3e8418b0d165a328c2a6805900f6342c94887c70f8a1eec44a941f1b3a476c8ab854519b52cb6254837306ea011c8c64b0d9b4a2c3427384e3194636742d78b2e961b2c346519517165e225c58fc59925e12c362a680a706de545c846889719b643043f88c651b2e17c42f684170b320e8c8808d5e95a701bcb334aaf879a103c84288c481a72f4c20b8bbe814f2abc2b58ad3014e04840918ca3163e16642e485d301a650946d284e70baa0dbc1ba8b59033634e4026913081a70ee41de836f1abe081458681eb25c6139c2748b61025236946ce80d31b8634e258fc0a719462b4c2b58123155e2c7c27085d92a2e225c44c80950f622cb401983a4965b34e40269382963f328c1d783bd06de4fcc6ce84e9161a440469c81b103362d62053cad3210615ac58f80a7165a2d3c6ce8b5b215601140238cdb2b8234e25adc3b9077a0dbc03780751a1608246d281f109c6305a5a7d66727e601bc08f4b2f808e06acae44b2d86de12a42538a1d1b4a138c6ce40a7a1060dbc04d80ad014e129c50f93830b42367258fcad30b3215ac84183b906e60ef41b783750bda22ec3e18b1f1a16047c10481f123d601144dc805900592c7e841810500de336cb3393af1b392c3e16c9444961b0ee41de836f1abe08140f58c168137026c05390aa95a70dbc1b88b09155e0ee41d78ad3161e34e4586910119b62ae40e9849b1b2e2c2c20884131ff52c361b785d30b5e2c346ce84e309d236946518b1780ea4002587d0830dce1be409f8b170336328c58785990b6a599c02c806f23d6342a587cad321060ee41de837106de) (q (ReplayFast.packedGroup 6 0x122c4f740cd814e421402680cd08aa2cd41958c9b05a244fa22ac37106de1d9c22a513f87720ebc1b8836f0936468c6544b35814e481c8428b35227e0a4c8b3513f814e481c8428b35075e0eec19582bb227e459e8528d30a27f0b445b54b35877a0ebc0d883bb06560aec6be8cad1a7e0a4c59a513185ea41ea848c48b2a890cbe848832f15de0cdc57c432f86620cbc591509195d22c0419e8b06a10b0bd4027837306de41ee31982609a8b07548124c55a6ee17c2606c301184d30261808b0096c70dc41b78b5d96162c5420b8b26965b33141498d9295ab30745b880d115c12b3e570822f161526ee1b8836f1602309c62a8c4d01a21a1c06941a3817a068a4dac0bd094e0144855492f912e4ed444a43a589c20adc335439f84320b0601f9256857f0bac0ee41a3808a2d3a053c39f014e0ee41de8c0d074a06cc10081a3199635146198cd503ce15440d9837306e20dd449782bf05820fd466e82ed136a26dc5ae809b03b630240238b2d005a339c04b84e32b9216bc67042c1980e2d8c17681de857f079c1b8933b0582522c4dd87f50f96147415f80e885830b3c0f3837106de0b0415e915f01c622c424096070be124be1b88931125e2b5455881db03be2cb41768ce7159e435416091669a8b068c66581e70aa20ee41de81b3040215ac1b8811b190624c456a915107ea1f3c66e82ed159e0b0444941a3834615441658b5b8002000c961498185d242c2165d4390189068e0d982cb19fe2d6c2cc81a303be0bb44c08b2f191526061b8836f22ae1efc40088270be21d542278481042a0654ae4805513012d6e2f6944511760b3c16c87c31a0e455c5ad8c8a83470eec1dc83af0dda0dbc1ba816d034601546458981979e3452165c1b3027e04a485081db0f721efc7df882728f617c4688875505da0b2a1d2cc0d014e0e7c1d28981199e35140f88d029a8b42843df882703ca04fc1b88375204a073c0f182ed20f5333e0f88cca93030e9409f8981199e40940f182ed199615441dc83bd06e20dd410481cf1a8a1f1c860907b8be21d546364d4581d2454486a830d1906339c59e8cf693030e941dc83bd06e242843dc87c51a8a40941008d0313022d8c2a880e905861f8a812c3b9077a0dc41ba8f758412071a6a2d0a10f7e200409f81e305da0dc41b78213090234be3b3844e9a030b6caf64c3385d22d6a1d2c3b9077a0dc41ba8c3309c23dd41d28ccd1a5e351469f92431a6200ec06287c10f3249646a98679041246bc68081c69a8b138427484e3275e323c6a287c124822cf43cc8d3124b2354a1d2c3a5204a0c2c6568ce120cf07c48335025874a138481292cb19c140961858d6303e2030459690251ba241ec3dc502589c2032406282cf00762d6c9658d7c874b40942748017008e014c64183a519364c3c16c95ed1989409627490251906325c1d280c1275e12a43dc908521554096271836f06ea06ac0b290252cb2359a812cb2f0b32138c06081d3165a36f467382db28893dd667f830b1a2a13a47ba4c33986640948488c8b19fe340c66580c1165a34742a5856d112e1eec06482cf05b22d6c6835091a122503c44b88950f761f140628001252142c61b9836f0c7e0982848cc83199e3384060940f2cce2254842c059254940967ba80851906333c66680c1281e2cb444a92cf19cd3dd637b86f30dce1be46458cff1a06332c02380c121162d3cb2d4c339a1256c46654c0d873e029c17792f9186630347ba90a506e20dd484294ff009a33fc9a8935703ca071c8125085806e151c05e9085204a4c8c2cc935719fe01340eb95c91a22065484890b1112e22643f887b128f60024a0450b18dee1bcc37386f9273a507cb2d854f229234aa848c531215601648c4861926d942160e88d0919fd409601b8d031a5e503ca19804d112e065443595972b913dd664585512796503c6478897112a01343f887c529fe3ffc0e88c96981b4be461984e9191615441d284a9093e0bbc2a380bd181a42ac7ba80591fda1a44662866d061a45a2606cc8b095e1b9c1dd83b90df20ef400b804d261e323c2da8cc5065208242d0830d03e230327bac633193612a464580bd07720ef41b894ff215601647ba81d103ae080464b8ca903ce0b5c7fdc3f5180d3dd69958c8e98674be461984e11eea3f146564f75986613841778f751f8a34527bac5511f8a07c48a887c70f961fc44008fd31a7e0134a7f81d103ae358c3b28db69b2f0df416b819b168d30ce97c8c331a2a32b4684c1f126a130ce1778c330aa2153c6958c738cf246ba619c051017a129c855805925f230cc6118c8a98670eec1de92f900a202f425390ab010201642a38c330ada22643d885b31b8633fa619c051017a129c855805918474a443e28895281d2f4e42284b90cda47325e7c4e901092d863e0879924b12d6e154954296b31ee43de88750f6214242688d0921612cee2cc92f68fd70e9465684e71ba10e9627487ea873f029c1d2839e955b07ac2a6803108865134008812f025a455c3dc87bf0f763efc44687e31002225c1d18d6d0bfe1d04109951708b61dc42738923115616f21cfc3b9077a08142a6810b017e0dcc1ba839f2a9a2cec55684a900f6429c016831900aa2d646678c972af6358a5acc4a9017e0dcc1ba807b005a0154017810b03d62d645ad8ce109d230ca5adc4a90a9a) (ReplayFast.packedGroup 6 0x1f3605384550916026c195843505f20ee41d7849b0ad60dcc1b789bb009221c408f87cd16c526ee26380a708aa122c04d832b086a0be41dc83af093615ac0918b6311f61d542a594270be123ee27092430fd521c6053848b06e60dc41b7804906be286c517841714a61f36343932688ab026c053832b086a0be42b58cdd08aa1f346de8871017e01bcb33908b1b6d21c64a98d108f9b012419583bb077212a45a7835f023e0c7ca6b8d1088ab026c66e80a7065610d417c81a9195242dc3dc87c50f9a36f422a8d110aa223ea3e6c09b19ba06a485b87bd0f621ee443a84e7227a54d41448641237d115605f809b19ba06a40538ca9216e1eec44b832b086a0be4254807b2156015caa58db6886b026c22a8cdd0ad6029c04d81a908aa21c419583b9075e126c1dd8435024632a457790b70f7a1eec3d888970f9a36f42b386af0cf230e23e6c4e701760cfc89e4435835210d43e6487186560eec1dc811f063e434c68847cd86e60dd405f806f169e00b4b338dbd1b6e138c28a89f0886b029c1b7804b009236dc6bb92151b962cf428a8dbd09c64a3457880a5086911562b580a7013606a419583b9075e126c1b9837106de0dd424591a301422bbc4f796908353026c05381a905aa0b4c66e41a9859e026c053836f03520b4466a80ef19c2115427480cd1905115604d80ef19c20dcc1b7931d199a014c83d41a985aa029a077c05705e642c2066c2f30c664482050c0bf2111026e053832b240e033405080ef034601142a3809b1a8a0bdc06f81d70352374468a8d631a7e152c0338c3a8353068c0d4855110e236149e68d3083531bdc37986e70df2115204dc547014e0cac1dd83b9240e033405080ef063e068c37b86f30dce0ebc37c849b0352026c1808d072cb6344417a84e305a6122c3e6409b834602f44388d851aee138c2458a0518a6026c5804871808a0dcc1b7913083530cac1dd83b9063e35f46db8d1505ea0b4c2458c0c81df011405e83af06e20dbc0378105215a42aca1080db0a52251c4a190bb27c6252c207900d29c235da050c0cd0346011490380bd014e0cac1dc83af06e20dbc07780a100de041485594e1128e250c24d894b081e36f4271851512990286053832b07760ee418f9207019a03bc16881a3017a0ebc0d4849b01420c0443889bb01a2309c4f2848b013636f42718c2893770cac1dc83af09360ef481282011376122c5cf49bb9ac2079c5af48719602122c6de84e30a2a2c0a050c0a706560ee41d782d1240e033407781a90936151c0d18045017a1bdc37986e706e61be41b783752cb63444271848b0f9a21c4068894b16c62c74016868701422b3c590487186e24094aa28d028f9b011405e80db187e27bc04d41a9814e0cac1dd83b9063e151c06681a3008a02f437b86f30dce1be41de94e11a8a0bdc10080df03ae06a422ad65b2d2a33fa0d4c30113ca301404d81e71852138c6b340ef85a2068c19583bb07720ef46e880ef1a2a0c7c18081f11f9a1f3441c81a91a8a0bdc1008c0483530cac1dc83af06de126c6db848b0682313411789ba81df011405e832b07720ebc03781052156538424d8db70916252a066c0ef05ee03bc06680a7210a481c37386f90352326c65682d129c2013464785b50b422bca0d4c0ef019a0ebc1dd80a70656421415d9207035235f427494e108aa01340ea913e83530a4c1688ada81df029c9039085019a03bc19583af07760aec0d48db71aee13a41498ae30fc22b9469e85d9009a174cae441a9814e122c0539207210a0334077832b07720ebc24d83bb05760dc458a8ae107ea0a4c5aa8d7d1ab213a40e887e11a6103be19583b9075e126c1dd82bb06de326c65482dd09162bbc5678b630d0e2c82066c0bd014e0cac2b583b9075e0dc409080cd019e034407880ef192e0bdc24d9091195103be2b580a7210a0cac09080cd01a202f406780f103520b3c1d783bb05760ee414982f7093603bc6b0848b15a903be053856b240e42141958121019a034405e80cf01e206a41499401075e0eec15d83b906e60dd424d8871130e00b403d80ef16da2dc46de8337291d21c61b883f516dd06a619583b9075e0dc46ac82f7093642446bb40f186e20dd40e381a901da14c485540cd814e0cac2b58121075e0eec84282bb240e02f41b983750a8e0334a7f8b35005a016403d80ef01e21fac4389401186a361462382d31aee07540eb913e988f029c8b38c47014e0cac1dc83af18561b0c19f8d931fe6309a623c3350606364c33c8fed0d7a19646235167814e0cac1dc83af291e306436183371b2630747f9d38b088a126a61ad207210a029c2a380bd06e60dd4a7f8b35005a016403d887128021fac1d783bb06560aec149808f0f5e1ec4404889905a2306405e837306ea53fc59a802d00f6481c0538547268a0c0c30c8fed1bc24e746f848718fd60ebc1dd832b0576326c6568cb504320b444388ff3183218641818fed198921c664d82d10432152c021832b06de21c425c8619045e3fb4b388c3490e321c4434879910ea3f7c2688cc50c8254ba59ac3af0776029c19590850576481c1b784a90fd62cd464d8cad05a2010c4e589e9045e49f259acb3522ce0b441698d76a2cf2cd40ea81d705a244fe89f8d7c966b272c1498d7d166a07540eb913f9ab2406c6984b3586560ee41d7849b1aee))) (q (ReplayFast.packedGroup 6 0x4c0a614c5471851207e24b881e9f6b00f47da460d8cea18328c1c071230546f61748608a3770f74a7251b783064e923eac0c10fa90fe61b483f8a233180c9e84fe980b64462555c9051fd22aaa8d5c12927a5468e2cc8c56a32f1dac3aa94c6a31b1dcc35c518989d245d624f95792a2d45b602d9169861a50128b3c4ff200144fe2a8805b26b2507a0b7c6bf0d720bec320816ea26352d444a5121822a587288cd2911f82455a881c55b0f8a1f8c0069290a1cf47fc0cd90e6a1db01d48764b5b8aba079c8af87b916b603127e5c0751f9530b644b8c2d112943ee0f38b64a1af00d4149808ea1a712e488c85f0a187014419750bd843e19540c44aab95560a4c16884e1263e4d12858c29327b9095e9d580770632095c86b509189fa579a844c0370f6221b48db93daa0f7186427e86609ff3219c00b832e9fe7152c27394309fa30bd43484de1802a0c7a6e5c1092a4136f60898fd09b271724a124d778a22358a6b3c52d0d19358e30193869aa7193c6a991529ac315844764d598b3212f26a9c34f0cd134f62ae93309a63171c2f04d2f80964862688c019232d340e7fc916c99ff00ec0634ce18ed617e266ecf3903ee3b82656d43f04b932a600c801f0169326e23d8326992f11849c74885910a2422647cead00ce39ca630c03d238e032a62fc03d237a12ea21ac301086a23e262bc5ed23d622ec00091ba98a7179c91e4c518c0e4782627d039214131360f885ed116222ec41387c5100a226c0748213066e51b2623c12925c530fe01995249873166492d4c35a98a17e2616c7f10f8a3ffa315c0c10c5530ae5928892923b247498c4c2985ee1d9c9c54c0d8c0e1ce48f04c09806e12e2602c6c30a9e15c25dfc1d529592dc60f390d496c70b44ac74b578e4a18148ba41bf837e0b8416f8f5c837f3dc41718f54830b060c0c280fc831319ec30b4157831206fc0ab91aa96ab400c23d80fc966b139c9b24b2d8b26062c09e4ae7809e4e02570cae715c20cdc56e4b2785aa0322592c7f91052440a591c09b1bb126069c2953480af015c4c044db80f6159c26d4b21825208643c987f328f52aae1498aaa963b506c3618897105a2084579c0051fbd2bc617d8ae58aa2430a571c4e924f92b563e288952a2d2b4e1b78acf85d258f2555c05b07f64f6a507c4fd2bd1279616a95ec9377546418f915286e702fc1b98375095252da4a4d5192b4925161fa8c2c92831f1c48248fd8f72154447e493b8f72521a438c9451282103c4a4481f86e20dbc1768d2e865f150c197445583b21f32197c63123ed07663b382f88353207c1a140ef85aa0b646b840a9877a171a053c6312d09028e05f8ad281430c0c0ec409b8146026ca39409d8ef21e0a04dc0a10ece029c361845501360cac2b583bb075e028c3df87bb104e225c04e80a91bc203bc8a6863102462cb415d868f15ba2acc19b844115c102a62a6941f198a17b469b8599165e354a04ec54d0cf2028c3dd88970f7e20040508767014e115404d832b0ad61b9c1dc86f9077a15b42708871013a02fc2b4868503ca083c10281950386074c92785b528ea2efa04ec56b014e0cac04d80a108aa1d9c43881a907760ee41d783bd023e26ec19782f313ca0cdc19f893f12762b7415d809d1556082c1048ad0813b0dcc1ba80a9013a00b24f2c0a108aa029c0d4856b0656026c3b38871137610341b8836f042a2c545858b2707a21c2c39d875b122e240c3988b24937719e43b3844115ea1e9c3bf86be90e310341b8836f08a2120410981e50d0a047c5658abb15721c2c39d875b1592245c48193188d0b15a43428fac8147028c0d480c881471154050809b014e028c3618cf70ece19e48a987cd19ce33842a584e3273a4f3444b8895199a21ac3e28875120a332c2b488710d7a16643208b2f2a6a320a357c1470429028e0508767013611540d480a7065615ac05183010606332c67b86790ad21afc3b5854d28da225444690fb0bfd1a1685e81008147103437386f906e20dbc5d48a0f189e28445838c5118c230ac091811f0e161cec220806f0eb6315c8559667122e028c023883f16ae16d49c98c5e88ab029c1dd80a106560ee41908679063e15a40d4809b0a9a1a1444b87bb10d603243b387cd0d5e11546708ce7241a33344388599165e320c47dc037265121c625a9453096e1864641802f0d1a01bc85646af87760ee461c46858ada029c1dd80a106560ee4190831f0352026c3b3845501921a143e0445589c219e4a3a87cd08aa339a342c56d01421d9c27083bb014e0cac1dc83210cf20c7c04d94750f9a1a14670939d19cd1a161b780a1014e0cac1dd83b9063e0c8427094750cf21d9c3e687eb019a1a14357908b1b091f362a186310d191abe1b787eb019a35f2342c1a901921efc4138801014e0cac1dd80a107720c7c19084e128ea203c3b386f9077a00ec34285c7090208540ca91630bbd1a1637b87851f5619a433082890c324d1222ac4e319c110d699e83408143029c19583b9075e126c04d856b077610d417c845509161f3443880a1023e0c7c5b18b010d0a2c8c361915303b30c0469540a189520ee41d7849b01420be41dd807b06be42ac091805316c61abc48a868b229207645aa4871814e122c0d4809b0ad6339c06487bb112e26ec43888fb2a2d26ee19583bb0772047c18f8c091a39) (q (ReplayFast.packedGroup 6 0x40cc1f28edf1d361014814829b00460712374c2970dfe3dca14dcf1120660f94236840520523b7c370839904ca1ba482988bd193609e41f2849b06de0a6c195822502be3dc453889e115463dde38194289ee741043974f7193561bfc39788ff120e421c40d8297139a27747d789e29e6f17643354f1187ca11b4202902909363b7c74d831304113b7e72690989d373a6c2368edf22b6405276fc52b0a62522a5efcb6517be17dc5f54e9b87ca11b41cc8e4d8dc210120e2c46d193608240e2849b00f2042c01680530361326e10e901898eb091c63f427982ba546a13ac27904e9313e13b80f319352c5e1f5943b0156528a4a4d2e121011e8e0f393fd2b551aa60d585de8a1b143411386a92c3914362868edf0ad62c5c7b886a9189e1e8c7b994771291313e58b8f710a1a3b7c3548c4f1d364ebc84587b91ee62234280854d294d313e2868edf162e3dc43548045289615348ea8f11279a3dca58bcb17229a393258bcc4f1e22015458b8e9b166a0cbc7b94c4f962e3a6c2868edf0d5242843df8801229a393459a8fd32b263dca58bd14d298114363548b171ee2313c63a84e1281e4cf444b8f370f7659a474d91570a1a393263acb171ee231d472690671f8a3a6a63acb171ee2313c02a86a918ea02e468882b9056216bc1f88c7f02d531d60d58c4f9e223ddc2708c4f18ea3dcc0338f7709c247ac93b94929eef31d49968f7298eb2c5c7b884f11e2231d47268d9580b64c1a63acf11162e3dc435491a9189f065458b8f7103e2313c1078e9b0ffa2c7e58f93f2962f154458b8f11279a4f2c2d090a51ee6138472680751f363ddc9788d98962f154458b8f7318ea4e7258bc5510d5231d4a0f940f1c9a138458b4c758d52225c44a87bb0fe21f149d78fff1d3631d479b46a98d5241ac7b984ff20d636547b9506b8d5250fc74d8113044e041476f94b5296e3dc26cac6a9287e3a6c0828edf0226089c03a8f9b1eee36546ccc1f10aa21f1c44b88bf01d241ac2b84d958d5250fc74d8113044e52d47b8849f1b32365486093c90bda17c4338866f29af167c2cd91b8a87f1aa4a6b8f7329ca089c086943ea9cb030c2b5811f29ae3dcca5a8f71093e1aa49d787b90f76223444b84ff0a9a50942b885b70bf21f8c34e95191eed535ea5a8f710d52535c76f810d2116089aa6bd4b51ee2531e03392b6a96b45343544ff38f76225caa546a98d52048c35481190ac63fcc7b8926b8a7a23b28cec53f24d53fce3548e9b1c9a3fcc27296611ee51aa672694c11ee246741138109296a042476f805b006e127c6ca855709ca4a44a49946903e21f1c3e487cb0b72396c435884510f2230425b8d550bfe167c354873d16ad467672694c11ee246748c48f76a97713a4a81519da9823dc42b587a31ee6393427480372976545c44b886b097218648ce54c19f8a52ee2879476a96f138c99654b5a87e3dcaa4fd2a72141522e2919358a8ef13f42848f730f463dc2a1fcedf09ee157cb0b853d0a823dc474d93af287354143dc54338abe358aa18c05b2925499e3e792c4a15300f493392909fe742a47b98ff32b62089a854c0830f464ebc9468f1f0f7a18642cc96569fe713dc8ab87bd0f624a3430c96191e3d1a6e34d8d548f47089c2a58e4d09ca00dc0308d9528623c4459a939d1d36225c44a88991fe60134860886b10ea22343d88195096e12e46aa808f0b32167c2cd8d651e6e42a42f887390f462d5aa18d68b044d49a601b9269216d509e33c831918d6196435f877b0d1905be033855702dd506e08785632a3d43be8779156a813011408280daa80307c469e41858ad201bc07f80b3016a2d540c294c0a7cb092492c53e3881a1d6a13ac27500594f7638e82609feb02fc2b48ff4983f041c0a4801700a24c3472b8e5d093e19cc60f822727ba1f8c43493e31cb2089c0838149009a01447148e5709c648329f1c8130f321f8c4348845117e041c9cb82fb27c6395c0a4804d1c5259ac90653e3a012551c16791951c854f762a7854b1cba527c72c53b5a3864eae3258660a74b4d042b6538f8e0a4c6497dd2fb12014e169c292650ec618bc34753858d221a4c31786252c8108f601a808a846b08f40028234a70714442bc4c1f822a158c60f53779eba0fd479746118c22088a377c6f50dde17a230ac02b04461bd437786152c193056254937698230c3460a8c110d42304a9c0c2231226184433053798e7e1dc29bbc55f0a7540b61e688c5081e40b4a7d53758d323ea29b2c8eb12494d6680a8405026a179c3ea5357877e0ec415d535191f210d43e38809104208cc20782c4955700d4555533d8aa230b4a07533b820a4752221c03d088540e60f59039275d324e3398c92a663143c7e4532d80ce308a995c70d0c8a190c1ed9370a65301847f953278c9a0622992c41d12354c7e05c80b500e64b9a981c31d1f592c8601f8b20a5b706e489482c4a54b1cec3ad93e507f91bc637786f10b8e0f1432b525987c6537a631c4210832318a92bc5630aed48f6295852d0ea5081e38282072631319e208841f0836319a90cd2c9036147de948935528d9478608294209fc300d41498fe089eb012c27a8075016d439e0f590e681e3030407851d586e64c92143c29f050d0e4e31b8392a38f014cacd406983de01a23f7c0330fdd42f616894ba8c5b18b485e51bf826a) (ReplayFast.packedGroup 6 0x46ec5fa8c010d421b1a5b2cb9723762e622e8c911210e0dbc1f2809f081a10fc215843d08761754247877f15ce2d942e88b9b16d611949ca8fb30d422e4a5b2cb7d18063ecc232873f0ee21a845fb45d19222421c04f840d087e10ac21e85d50efe2b9c5b28b7f0ba211949ca8e9b0d422dda5b2c911210e0dbc1f2809f081a10fc215843d0baa123c3bf8ae71f662d945fa8c0108ca1a849ca4b65922e240c5afc6ff0e5d2b9e5e58bcd17822f2439b86e321ee1d6a55bc6a50d8d26a6381872e924b0484492811893373dbc16c8eb6853b012414e49978602038a06bc04501ad262e2388208838b11c423781c4924b150406f45378a6e14c401645d1857a2db214ec29d2051025e08f809702050a6e0fb93bc81ab027c21f843b0d1d027e1f2809f01aa08061df849a82b3256449f8335126504f64cb89990059035604f813d0f02413406a815929b608042388edf158a2f7c0d58123023217442b19386838b01bc07d415f8d4a4e8a09ec0d502b2536c1f2898b1b8207145f1815f1dbe03540ac94db038a04f45d28bd717ce2fa45f5870d0e5e23fc8438faf17c907164c580d502b2536c1008471027a3b7c04f81c505362d7c5d785f70b9e2e8a14dc3e502be11646e0899b05362fcc5ec8bed17de3ebc371912285370f9422c8dc113361c1c4928bf9178e2d9c14d8b7904924d5c0558ac685370da4390826907ba0a6ca7b492587ca11646e0899b135224945e649a98e0e11641b4892518022da439089a916fe09a41ee94f711fe210c0be85cf17c126a6124935701562b32492c6a51f5e248c492890311d61b14363856b066a1a5c5648b7b0156048a4cdcbcb18062eb45f88bfb17fe1cfc352899b0ee126969b286c69317355c4c5499bad06248a4c5c0d502b2536c09e81c507ca40645e28ba7057a2e42371c7030e122ffa0e5c3dd281505660ac81ab07ca03547bb809f03964a1415d41cb840203547bb847108b204f476f81c503963cdc3714985844e395c2738f848dc73ddc5f5872317ce2f0c5b28be3174a2dd434b83dd06d209a414dc8ff03de210a0e5c3e5250a31fa0acc0d51eee4a14a5040d5840211c40e280d50a4a14d40e581cf2132056472680190e36528464d86e31a0a3e8c28a8ca881ab080423881c50536148c0e581cf21320564726871b2942078c06a89298562341214dcedf053619fc3c1829b1c9a0564a5090990e3601242ec8c9b0cd61b8e124943b01b514e644284ea853704f40e2820108e2072c29581c7003e0f94a7e83990e361b8c8268edf0d7e1e0c2ec85cf09b2195c33042799b8208762a3868c84030f9404f849a827b027c1f2846f093503de18f92d70641027e07b9033027a148429383e5013e31d4100821d2942057414d82750cc5087610080f7206604f404f85210a4e087413c42018a72174478881c520d640cc09e892904022dca111c6e3044509e61f28279005a528402481b08c27184c27e8656925303dc819809f0a3e24a40a98102925303dc290852707ca40cc09e809f18ea0d3474d8662813f14e42e88f1120d640cc04f80791dbe054c5ef449185b6578a0a9c4710409027e07b85250a3e027c237828109224f7c194409fa0d624a404f822502a60cac0af8ab6813f14e42e88f11038a41ac819813d130a080404f815f0656054c494822509fa0204132899b17be1df44c5870328522dd24c2d06b0a721744788807901da2dca494c15307ca0dbc63f90210dbe403c1428662892311bc14095ae82a70f941a982ab2aad04f61f281530279091e4c68269130d03de07b943d0a7217643c183e520421b7c1b7900f09221b8463f8f9f0cc619443bc40f7844a41ac195815f133603dc15589a481ef091c7b981c502a641ac10080bf01ee0f941b7827918ea090410e8365201d091e07b8f730a7217442ec899b044a054c835832b02be0aac4d28247130a09e410e8b72848f0d4474d86631252091a07bc2ab1ee614e42e885d902a641ac0e289a905023b7c5ef80f7040126a60af906b044a07147b981ab0a7217442ec815315ce26a47b880ed04013dc6287811b00f22dce76f8bde93530cac55b49a5930e26744d487031d3650a413589a4935326344c38f711339266e83585390bb22f9a4c5cbdb16e61ba45ee4985933626a44c28f71131541ae8198f7782b20772726c3e51c992b9e7bb8ae706ae52840ae80dea06703040e283e506de3dcc0a9815929fa073423882010a62148c29a9033201e3e7c03c829b18ea198a819c6df236a40827b9c53907ca3dca814c21d04b940663198c7e9eef46b480894a09ee714540d84f118bb214e67b9835106ae0d6478894830656057c1f2899b130a262c29c94df044a3dc44d445398a72149c3494f739e22520c4944ab795662b0455b8ac91ee309a47bb4f119e221c6c36f836f0cd612447cf4f1187ca4084155962709220f941cc8153213240840e2836f201e0874788831300f209e42948531020607341024f1187ca0e640d583e50732054c84c902102ba0dbc8078f111ee209543354f71843a0d7412e8281125a31d2788d09907ca0e648108669053614a429088ed15ce046a100c47104013b7e39484732b5d3a6e237872b050656ba100cf75040139360ac81b0993705640f1413d87321b9409e429b84fe0a6a0e2c3e508da0714726902085370a1413c41c588da)))) (q (q (ReplayFast.packedGroup 6 0x89c6a581b11b2d16062ab855d1bd248446fc451383ce016c10c8037093e444462187c709ca1e446f481292422352c6fc8c651faa4aca077c0a1273e2d3c05080ef077215842af850f07760dbc5678ff10a2616048908cca8b031bcc1dc877907761bdc32b83bd04121604272860f19ee04540f88ad68c1f0c3462e8c5b0d4231622c0c6f307721de41dd86f70cae16046f84513810a13946c28d1d244237c2077c50f169e0c9c05083b9077a0dbc0779403159e519410481150a2602142728d851a3a0b648544513806e0dbc665860f19ce333c66a8557182e310c1178e5a81df143c1b78acf28ca045401b849f0a26332c683808522ae0b643e087b9288a203c1d384b1268a34ac14480ef2325144e24f92c50ab61f1c3dd93af286221142db86730a252d3e04d832701420ee41de8cbd0a7e143c2e88c8b041207c45b29515022a320c9d78b4f0f72541465a4b658dee1bcc1dd83b90abe15847f88657198a1de46084b4fa98e322a307cc8309ca339a289d19319ed0c9e0508c330142183c193810b169e144c04d8d2319de362c376c2d92bd9183e97c80a08a2702845b28117064e1a641dd86ed0a7e144c15b961b0c1d2d9602b8b22864f0c9c04d8b4f1bf22cf46f44b4f96360282193c0a101360c9c58d92f919dd0c9e050810b01360c9c6918b1b822e4e0a193c06725221f1c3dd832723462cba193c057275e428469f40578142015c58d92c901360c9c6198d8a864f0c9c085803b169e348a58dc32702162c6c04d8d231a9600e45a7c0c50f721f149fe92911ad6016406096669637045c283857880af015c050832706e6141458d8c8b169e01548d1911e969f0c9c06183b9077a0824301853d0a0a1bcc1dc86f9077a0dc41ba857727a214aca1b8779039e076c5ef4b1b80ae2c6c1d783bd24312c6e050832700ae455c3df88272c2217b21b9c53d06e5015e050809b00ae362c1938cbd00620b64b3e80c6936b0bec18c87a91bf1249610c82d92c011e5e2e9878c86e7140c2e8432781360c9c677850306e517460878fe486e7026c1938cef06e6045c0878ccb190636549648ccc86e7026c193857919dd0c9e028937b218626d41dd83bd25f202020d1c807046502862e880a11ae21bdc37983bb07720ef41b98ca30092420c5a781a30ac615841048d0b1b621de419386570b0307c460841a383461604a8a41a386e6328c0508d710092420c5a78da503463674089810d19b6531c685458186e6328c0508d710092068c6ce85210a8242b41af8cdb00b24adc68543738a7e068c6ce80a11ae2421466d93af0f7e209c3dc87c51a6e4b14aac85f11a72342c6d8875500a60dcc33c86931b4a1a3416784e50c321e520d1c0a1223635c2050c581229a2c6c2c08b650ba2068c6d880a1059e1e5c4924b6596ca1f1c58d8da50b02026c6d587971b624c5c6854b6596d2342c04d8dab0ac61eec05082cf19fe2d9466d4b6990422c6c6d894bd01412d966de85809637160458d8cdb00762d940518d0b2106599c02c92b496cb174458d8cdb1b3a160405082cf0ac214fc5b2857b021a342c59e8da516cf019c8544b658a26160258dc581013636ac2b08dbc8b0317441dd8225075e0aec28794330b020eec376860e8b0314fc88c40ef8df20ef450785c6814308941dc83bd06e20dd404d8dab043214fc05080ef05ae336c28690652a2231946518d9d1a7216842c08d5f03aa517c0e381090411160609491cb1b4a586c08492a31a15028610c858119b600ec5b28b1b013636ac29f961b1b4a128428987971f9251946d880a10a9258e25b2c581013636ac29f83bb07722d94289810d229a0c7c4928db10ac219e49c593d10ef61afa5b2c58119b600ec58dcca3163636c49108d0b01362d7c6d54b1b813636ac29f83bb07724d6c33c8fed1b3a186406387bd10da12e427289bb1b49160604d8dab0a7e0eec1dc906519462d942c0810916360c7c2b086791fda1af435f86590ef64f422c0c09b1b564cc47dc801707760ee4190858101422ba25b2c09b1b564194651853f27161e9ca8a8b1b9b62042468580a100b6157497f4b13820e4022433c03110ce031a050c0a11b620c3468549259a163674af68cda90cf4474aea46819f7650122e8c09b1b55162e018882c83972c4c2078b1a82bb219c00b84f32326149434084bf0982162c31a40d588ce05d4421409f87ca027c21e843b039603540d885d102ba2494632812316bf158c573c53f11d9174624b809e8397027c21e81cb158903562e8863301a92466299842a8dc712ac25385b48ba303541f281ab204d10fe3a990ce8857148434941f5a3760f7482441cb813e103421e8497091e10fc215843b0baa1dfc57381cb17f22e545fe8bfb0e7607d447f8b5e83eb11943908369109e421c15e93990ee22ea40d9869902a60c845b3826504ee07d45bc83dd1085072e04f840d087e10ac21e843b0baa1dfc57381cb172e2e645cd86ff0e7611942e888ff210e1dc47d786a117023a6c5c945d18e5e2e5a0e5c1cb013e103421f842b087a17543bf8ae70ba22ffc5ee8c030dc6449c39f8465210e0af43b88bad0d423a6c5fb45d18e761d6c37186ff17b5072e04f840d087e10ac21e843b0baa1dfc57389171232240c47585d116ca072c8dd82bd17563a6c5b441cb813e175421e843f17fe072c5ee4b698676) (q (ReplayFast.packedGroup 6 0xc6c1434bfd81de2c8a283c50717f9388e1d8917690bb105c42e4a8190164a1a03cc2e31c45008603c802093b30ac4ae2462b8a1618aa4e5c0332a6d08c67e489d9139e08c44e54a679502299a841c26904d628320b1c4a70956058c841509984e224fa21fc5330a620f0c236843e952329c42588a90a10b299454984b114e52a3621b9052915f11fc4574a8189622a02536ca8d096229b2841c71d0b6940c681885b4a0d7132454a504b8a6614a4824c46f2c6540ce290801d01b20d5c06f5031803a00a40b285d502d93fc6299853109560f0c239846d1fcb1d4c82c4345913a20e41a24fd5acde089a7e4d4d5045608b4511425f80560074319825e9f830f7ca994ccd999a0c341818ee09f7714cc29085290d7a3ece32d868c9eef0b444e54f758e521d0c8674f7385aa3ab20dfc1bf1d4a3a7416e8e929ee30adc9224f378a96423a788c2d524b93b7e02184b89d371dac2b94df1803a008c9664d078a62341a5b5c01d004614a40798b6a949329244e14dbda0b21a326d8c27b0cad36ae4ab86a112bd292e28a812284f349641f1827893ff286c20b8a2e93df292c52244198832104420989fe883327bc20c8a529b4b36944f7841514353696208840f13d129261058a489b3b148400e80db088203626cbc33b13dd361629985210c663f426b8c943081e251a6afc94b12ba10744a142a18d860a826a2c00f046534e627392ec84a7294c515840f147d090e1218253005934ae0bb83df208a1cc268ec0752ca1342ea96889497970c349f840d381a6103c20e8bca9a0f00a40e48437039d03962a9806703e2039467fd2af21bd2b8e01b8ae299ef2eb444b4ce785aa3c5a66dd3bf22d5333e00b80190b7e165c29584d8999b3df41808ef484df012c285931e84db09bc13687929997411c6414cb588de0d448664ae189020cfc5704b99818201c49e248a587be4114a05481f8b0a207c45285a4869b0d345cc4ca9867e1232651c44927c9326e21b88ca99170924a3c435387ce0d4c24d4c8388ba123263ac3e10876126a62ec19b2735316e95484de98b34b540814c558b6a460c895924496eb0a4c5ba49a3930e264411789a2986705d4a354c2d8e560a0c1e54c178d720a0c35f44bf8a8612fa34fc5511b324f2434f869d01d253142ff4c118aa230b42b8481588ba09a41ea8814981b19e435c41538306054a601c75d0d190d1e24583469803010c9a24bff8e764e3a5fec04b223d2fee39685e09623153418c8569162217fc0f2810300b213449a19516962323045884bf980760b645fbc5512b052fd601d908e97e74eeca5c418f831e171a26bc72d0e56135a5f8cfc11fd52fbe0c1847f1f6507061d883b503820812153c2a702cd2fb60eb94ac97bf14cc29082f717be1a4a31bc637219d2fae290852911d9081e1e9820697d316d431b93dc97cb1d743b190ce97c31dcc3c24bdf8ec21da48674bdd89d22f6e01b930a97b34d5c8924bd78e2e0e625e6c547009a483a5e4c54b09ce15b25e2c1d505d6100a5e1c6930d221d5430c90d291930b64959429784d20cd414b472184e21ab4464436786ce05dc1ef872104d2213448593188da7421c45387710da616f2383c53d0979181e38387390c0e1b725e0c2b7292d2ebe2d0849f0bda22c445a87e310da19b48e6916a975b430462a884497570bbca7f4ba980b613a46114ba78b325432589c5992a250b9e1738b12974b139c9124ba380b6154401b84e92a012e6e2c885e897330f9c13b82ba972f4bf4a574b958e0e3032277c4ef24852e465aa820496ff0ac4aaa4b7d823258720d4c1a921792dee24f8b628227044cb0e4b79912e208485e4b778a7a358215fc111057d184e02d88950f8a45a212bc56904ad097612e90290cc6184c33542bfa0120afc8be4b738ac214fca0d94270ba12db629f8679236903361c780cc95e70b54579923a96d74f0407e4b69a26603f239ecab3158e0cfc55e466fa10e1cf43d2866f0ee1025e04b812296cb16140a385a4969f2c5c112903a969b111c7d14ad7887643324dac1c1128b03cc10148cb8382412a0c8c19127f1207e0bb81a08df305dc2c281470b7a40c40d046f7820e232a289c2d7257d0ca63aa9454864f139404240ef813602845a780ef06520c9c2898cee8b0313946aa451386de2b3c6c582d9006e127c06587c10f721f0c3cc8875136a144c6f484e500c2478c6fc91f318d5144e90883a71bf10dd604490ee864f0ca404d80ef01420dbc5678d8b0a8e0bbc083814901ba01346a583271ad60dd440f822686eb0dc41b782d706fa2512194c09b01de02841b78acf1b162d3c2898cef103e0bbc11382d701de026c0508b4f0a2633bc1ba854707760ee42c083291fda186469186f70f8e4b1237bc03710d612e42728a0f1bd11606691805b06de2b3c6c585810dee4c046fc46f78a2633bc2a38d2324223fb46f486190c1f07c472d45139a460dbc5678d8b0432021416c922109ca42dc7e18df9248e37a21bacb4f01de026c691805b01420dbc5678d8b043200dc24f854706ea052406e804d1a960c9c6b581290f261fcc840432781de026c6a580a106de2b3c6c58b4f064e015c37383af0df20ef40ea85b50362089c2d0819b05ae2d321bac28901de026c69180a106de2b3c6c58b4f064e0ee41d783bd06e20dd41a785810a2635ac6a28f7503a2) (ReplayFast.packedGroup 6 0x275452f833f01de101c531962717c9101e2408a5f0056007401180290eaa46ec90c8785121640d488c8a310e9a496450e841d29ce40f422f89f1027a26f421b8406852f29bc53084b1151d05668bb895102b214cc294877b12960a5c32086b912b60f6440d836f11b625644af8dab08c22474246840d17ca0edc6da94df0556582412a8662923b2184481894b29da256a46dc81b129605644a89224903745dc0ac877b12be256c14b8641129645dc0ac877b08c2206c81d91370e7e25644a18dab11b5206e4ad881b128624744a5846112b60f6414b864122ee05643bd89591b56251c3b8931912361b4447f841b11ae24e432384392131206e4a5846112b6250c2bec3d9081e246a14bc29712b513361b787170df50a5e4ac89570e5645f4266894b22ee05643bd84ad0956257c4a1893308c24c64a738907083635c440d893906e21d2421c86fb127e1c4c56b8296899b45f42be872b129645dc0ac877b0a66148425684a7095614a46d8865d0cb61afc2bd8bfd0ebe46b44a189551272106c26651ad9296056421c83491ae214322bec94b22ee05643bd89510afa40ec6d8913712be250c34c845b235948962be8ca3207545f68bb81590ef6252c3958717095a12ac1b786fb0e92290439a84a922fa23fc843895f02be1dc49ba893ea2fb53b44a5515b883627aa549ca9326f228da89bc159128e256421c8337127d410e1fa8f3c9483118422d8a40a07724e419e8958929725444a54d5f803a00a489b4c9b876e0f0c24d4a8d8e2a1b8a4fdc7151ee92576513822b13f525460ac802b003a008c014878112a11ab6356915b15411ab635286ad1529253647782d71d31249e1dc849a84f71394546415984f6249c0ac893312ba25644a583d50f0a256c3998907121623ac81a9119128e45f423c41598a4214cc0ac894d129f10ec349494d82b20f84496c5330a421a346e08692924f09ec499815904f615f41f085330a42256419d89390876370434646e98a66148425384ab23321a320acc6e904f615f44998959067624e481d895b12ba250c0ac922520a6257c1b0c737271d0566374827b1266256419d89390afa0564237894312ba0d8429980230a5210344968417128e414c64d80fd01ee305c19146e986c2483c4ae895912b6250c8e6894d124e1ba42068d5f082e433423689468dd3483c374895912b625748e6827b1266250c115894d124e46ec485903512720f741b084ad095214344a7866920761e144a58fab190624fa81dc4411259253e015801d004600a42ec8950929b09ec499895d237623fc843894f03ea241c47589432086253432c903b0336081a81dc94312ba12b42558417128e18bc36390231b551ba613d893312ba256c4a1931911fe421c4a786e8951b138c72949ff8f0a2a34129c9ff04a52b5e4998943045e25522bec93312b20cfc4a5427b8afa40ec1b0895d0a6614843468ad7248e09ec3c2847d243212ac875877320b1491e1b78371013627fc113503b84f62b5c29985210d1a1e1423e8693243240ec2be827706c2008c07b90eb0ee6491a92cc4ad09560dbc941524785ee0b3c30c8289003a12ac92382bb0cbe41649e1809b13b24254677524789560ebc82c511f88b64a926ced05313ff447c4ff4ad784f60d8481d834d08de25742998521003a008c34686930cbe256c0598ad712863674206842d244b4e3c39d89469b3b11bc00e80230166367417c503b92ba0894907824d04a2256c49c903b128548663948784a41f14cc290868ca35b1cfc46dd5bb263109ee294853304f61afc6d8836112ba257c49f895912ae3ebc49188db120653e44aa878512b64c644a1836f0e36246421f8c7484f709ec3bf9176a3530c0c1868ee49b6312b42548db084f725744a5893f12b20cdc22e85330a52256c37f83d9235a1af413d865d0cb61cc49f391a8a35b0f6437f8479235a251a8f9c3df0e61478e1ef83d714a1473638586ff145136766ce90cca3973b842718ee4831f12ac254818ea35b104c945516988ba0f64992503b884240ea1b0c36106562574151895b0dfe1cbc48388eb22d246a432d895712b214cc36386a3127e0d2421551a992b212b425486610cae45f634c86c6a2d30d844ae895b0dfe1cbc4808891120e23ac47f88d712b20cac32f865d12aa255ca7c86c7127e1a646d58349127253d423c8946929f12b425483a904d209ac8b4893f12ae257c7d4869927290d864ae8933065612b4254895912b646ec47f8907210e23ac8bb836112be3ebc49f86c70d323ea46d54361926625644ad91bb121640d4480902b095a12ac254877f12960d8488c8fab128e19a433190230bb2174c38d8927129e4e4c4a1517780560074011802912a145a625684a904d209ac49f8fab12ad456e3518a9a941b1a845064aa591d2239448190872376284c7d78aa4a24f242c81a9118a23f10742098a18955f28f45578a28a0830f5488f88612232449c51e8299208246ea88cc3d52231449e1ea83a904d632a4891c4131471447e481881923760a641358a96a233116c2098ca8a1ef116c209848c8afb180c2be4079807e01e2569cad32d2510fe239843ea1a700dca174c038cfa300a5f7c3eb17dd42b617694caa0c70f4483146958a8e1a5260fc10b183d318e20f8c629f9300f425c45618ac24e1a6b2c04d1ac9313e1a78c4e850f))) (q (q (ReplayFast.packedGroup 6 0x99425584a9077a19ac2e3809b027a05642548de909ca32f405585e0875312b425584cc84cb09941e683a90efa293a1d4c26510360dc41e68a3b0e521d0c92c8a270a4214a4207809b07521dec2bb43cd84ca206c07787290e8649642908529079a0cf43bd85770136114434389e888a30dc41d4840f0d0e27aa1e6c451079a099440d83710e521d0c92c8713095612a450d8a2f0e0a0f4c98c877b120240ac37486e30bb51ba609f83830d0e3692228c77d04c90f36132877b150d0ea63b3822684cb056429884ad094e12ac132837707521dfc431840d107e1ba454e8a51154629bc1e68719204628f4227845108b603442ea897b10ba16d410588d72c52271c4a28a128dd320fc431840d04ca129c25582070dd204fc8cc8a708dd309941d4877f10c6103441f885f040e04fc374486181e6417a374c4ad095618bc374884f20461cec519485f948a081c09f86e8907f218c206826507521dfc41f893314a120fe13288630e2210341e6883f153a4c64480902b128d20fe13283a90efe218c462840d127224cc1e68711081a217c4bd893f10c220fc4a3c5a1070524fe0ac88d7091a284c22f91b7138d217e1e6871106ee05649c9814720562abc42f820b11ae26ac4e389b5142524e6132886302b20cac19b833f067a24e44fe8a1313be09dc126893f128702aca54493f8b3225ec10589c7031e177a49cc40d1267168410348c5881a056454f8aa314a626a4103890b027e051c81a897d135e2314195833f169e2782462c3d314a610341bb891b118a117c51f89c9086e205c45748d7866e320a431c13d04ca0ea43bf86191232235c5518a5310c6103c8298a3e91af1dfc1bb88d714a2107430184a9059e18640ac84a7003a12ac014822709c613a472c893314de31842ea87191d4e16d406881649267007401484a90b3216847eb8f1c91af0ddc30c8d9d10c7081c368c5a1263645aa1d4c3a915111b360ac8357219a007401186cc87531e3423985290a4215dc1328159003a008c54383a912320d5c86686cd13410ea620689a1085e2ffc51a426584ca1dfc1d48a208d9b03441a980b702450ea629082650a66253c1f08dc112310996394826507521b3450d4649895219221d4c2650da228a413283a90da31ca4366c4a924b21dcc48c86499b8210661d983e32ac50ea620c82651b3a414c50c873b109d099620c82651436289c09e8a29239a0f64398890b206a241c47588ff11ae1034431865b144a24cc368873b1432264421b89e9067a123436683a909c61922499c40d109d218e5148a27095a12a44e78669067e3eac4998a0084cb103430c8729027a14cc290801d24b21cd43ba877304ca2464167844704aa31048568669051243ac4318a05109e284a431c995109e2a7454b83370d463d6c84a8ea284cb1ca492c8773095a12a47d58db104ca293c54e8a1113ba0ccc49942658e5249643b98db1095212b47d5874d04ca28145098a03139a449c8dd42658e5249643b98db104ca0cdc19a89d284cb12a4256872924b21dcc32b82651b621d344318a5113a646ec0fa890709d223ac3664863926628f44ef83d522322184431881911d60a6427486cc92671bfc1ec8ccb0e61106639484ad09522a7c5518a2b24b224cc52987750ee60f6420c840d12723eac6d88a1513c20cdc641904729e124e62068aa307b22a7c2998521153242b433490eb142a0cdc3518c8329ba1b1a20cc419123237041f1866888331ca492c877314a61d3451f8a9f095a12a47d586571b6228541d983371b820d6c20c850c92671dfc544491d8e321b8a46dca33096228da427c3d90dfe4bec398481b8e263dd2390c4ab0952176a20fc8e50d8d0e0625684a90d321a847d48a5c840b09dc334418782462f7c866413d94b2206c530813d14ca07041ec83df07a6290c4b68a1d013e061c0c18a570bee26f20e0ca6114be29940ac81c114860d643c083e714c61bfc39b873111fe240484388911f5e281c23793e3093507065308a5f14ca12b425584810f0a1ccc47f89011216235c4279087205640d40e0840d040a28c41b887490702287438b86fb078622f21c0c205146229942998529083627c421c86870d7e281c52d8db10e422972102c40f0822287465189f0838311842468337067a281c4f88ca308722874518870507020e0c39f83fd0ee242f489491fe827b206c530802b003a008c014877b0efe298c52186ff07b21cc447f890b109e40d420f88db076a0ec41f183eb143a25b420e820b137a04f40e08205146206cc39d845b07f9107e0ac832b06aa0d3c4f88a07083e320a46dc81b02b2236c0558a6114be1dfc52183d90ef6298c37f84ad09561cc44859035123a18cc31782bb204609dc5188a07066e43da48eca610dfe0f64398890711d6247246dca6110361dfc52183d90ef6298c37f88db14aa1cc448388eb123a29843bd8a630dfe1dfc52183d90e62240444884ad09561c648118a310e76104c3ad48db92da290c5318a610b3253cc483890111d640ac9c98a1d11b6247652f84ad095219847d58db1140e1a6419b86c691b70074014825129a631fc1538918903729843358a5f13aa206c52187810efe298c53286ff23761cdc47f8901210e22447d78a070c0611bc0ac835114c61d6c0ac85330a4200ac00e80230052103486680b702461a4c068813c9037) (ReplayFast.packedGroup 6 0x26ac4c38961136226444c6899f08d20d9a1ccc3b521e10ce605787828463007401490ae815f02bc287813c8377443419c89dd067a274a057c0af04621e2c205844507420cac64d81bb07322f921d0c40b088a03bc1d08c9b17c90e86299815906ae0d4429482310d7e03bc057813d09c21d54290849d0d222f9430c928d0e260f243968159074249f44c58037020e042c6434713856637ea225c9a7130e0cd44c6440b815e26821ccc3af01de0cac24d40af815e0dbc1cc83b717c90e6605783990892328c1b78dc106ca2f921d4ceb701223aca1ccc13d046202bc205844b0052176400e85d302ce413438b876707320edc1f183a90e9226744d88989040e26ac4c98411192d112e057840b027a00a42ec801d0ba6059c8268994881702bc225836f0a6614845f28691076e406219cc339065a2812057c13d0bb2056400e8029015e174c0b588db027a00a42ec801d0ba605ac29985210816197c348440b827a08c427087550a661274294936106e21c4c32c86b90eba235c867840b008614cc2908bc28817560469a43718a66148434840af8eba04f405785d90ba600a400e8165133a26444b0809b028e352a057c5330a5202bc9ef8be4815f02bc1e38be4815f12b4254865706e21e0409e85330a4202bc205865f0d2205641aa812317ca0bd41db82ba8817198c38990cf0ece102a057c4ad0952195c09e8159015e198c3b3813d02b21c4c86780af06e21e04205c6870a42007406f88c526c2337c4c482d91af10dc64938371095a12ac205840907861d7a493c53100521d9c94a491b8bb205aa462cda5145e456c50c48619436273c1998a0084631ca4118832b01de2f92118c729027a05642998521046202bc32f869117ca0b3c14484a9075e0eec04d8de9197a0aec17a886719dd08c609e88610a2a27ec04d84a91bd21ca43a183a904be217c0778159197a246c91389270461218639487430752097c43088c5027a056405687290e860ea448d8be501de026c1188159095237a465e9227124f33bc06889a29237206c34380ef013632f41498f76918b1ca43a183a9003a00a40b588c51236206c34380ef0136352c16889f313d2051c4b3491b918a1ca43a183a9046200a400e816b1346056446dc44d1f45231639487430752097c430cbe510bf026c6c545e3953e294c19f89e08afb18cc601429783aa310209ec5330a42178c09e869284cb0cfc6cb4207930e265419f89a6827b04f4af9813d0cd2589c2be85e3040e09940ac85330a6214842568529005212a40dd8be506e20eec077809b0cae1afc18f80f3039e23b46c582271ad60b441fa89ea83770f0c1dc8be4827b231415c8159015615f4103829704ca12ac254813d10be218c38c83c12b9504f610388c505720564055857d027a1e045fd892717c904f614b8861094e1c4c3aa85210a5223b410388c5057231fc0ac80ab0a66099432d86b90afa178c30c813d093a12ac3c588d717ca1cb42ef85990b6a11442fa81bb104e369444d850d1b9a301411341bb895217d445888b511763efc43687c309764ebc0018043230e06ec0e88d5a91af026c1598df8918b21842be820704ca04f4254935710c62f643c5860321662f941d783bb0575218e892878490c318cc14b485f8f0a126c374c3b9087d15f619580ef0a42178c299869317ca0f0c103875d02b2589c202826506b20edc1e48297027a14c425491b5056e31fc85985d1022a082464a8995132226ac4c98a410af9178e14b86870bc51b3619a833f1409178e103829704ca1e142f1835307723fc22f1c159040e09943c283570402326c14b8533003a14a401484a90cd2123cab186bf2096126c63a83af0bc605ac36686e90a6614c425590151fc91ba60ac8531005221840e446cd9f4605622f1c15906ae126c1d78201193614cc2988521095a12ac29480290e321bec3a99015063e03cc0e488ed0d9908061d98200891f056429984ad0a5212a465a90cd0d7e5812103c29704ca1d9c3c287831232110424b848f18ea18bc22889ab08822644220840d040e16844ce42978a520a5c2908cf4852f09942f1878b0dd20a5c907871504ca05642998521094e00742558529005217542da866b0cc20f3439586bf069e048c3488be505ee518406883af24c1178e9078781241e05642f183e90cd60f341ac904b10bb1d9c24d45e397f6483c2f18be48dd31ba441fc72b0cc11ba690786e917c91c065288a4712d61c0469546e9852e483c38a87550b3205642998521094e0074255802906de0ef41dc80ef0cd602ac2da8165013627642fa88bb0f861a44a5c80d119dd178e1de84ab095234c221cc90902ee1e7c0d043a19516270c2fb8a74852f09948428297027a14cc2948a6d0742178c4f783d908c20f3434c93df0d7e1ba4258953311fe2404843902b0ee21cd439f83a911b6287c21c8fa113e51ba623083d914d226a447f90870ee22a4c39a8439075227dc511833d0836246a2f1c3a104ca1e0429481590a660f3435f8767196a178a1e6c66b1b6219821d0c661052e04f454886ff04ca421439b878502b219ac1f383591b621a64825849b081a0f34534875b122e244448190872a660e849ca43cd95221bfc39b92fb1351099613285330a420f3434644cda25619aa228c4a7095640c21e6c77b04ca04f41e689fb14cd0f3629485210aee)) (q (ReplayFast.packedGroup 6 0x16d42ea859902b214cc290801d00524e142be82cf288a3ab40688c6505de114493082791ef2357c103415b8a4214cc1e684a9015e129c0548dd10f2e433c0ad85e1094e02bc25481590a6212ac01185290052063c2e383b5078225cc4e18a4903e207ac7788f490206073c20083510935056e25380a9015e12a46e88797219e148429488ed1f2205640ad83a11b623e4c5428a830d861a8c7bc834f141502a62908529015217542bb80af094e061c591815b8cd61c6433485210a5217542bb84a90f2e12b425384ab219e0e84ab18fa9078a0ecc1df91ed02b606ac2da415ba19e14c425684ab004614a401481b102b610fc081815318a6073436790230f0510fe0ac81212066046a0c3c5210a5202a42ea85770f2e056429984ab015619249c28be506aa1e343468ff1030d0f765ef81228743056425684ab0a521dcc1ee88d30ebe32d43c540a98a6614841e685210a520e842bb843f0c9217843cb8be50f2e148429485770c92433c254878d01521ba437885b10cd1192605784a709521fac6ec45b182b20d640118529031e43ac0818120887f148429483a10aee02bc2538459164610fc37140a9895612a41ee80a9219d11662908533079910fe3cb85b1219e007401180b70a4212ac46882b70eba4e143c6843f003a00a424d8c750882059221cc65b0d710f763b98782874314cc29084a709560e842da83cd8e2a1c6434643a1815e129c3018b230b921e5c0ac85330a5216c48678775079a1a643b986bf074210e4324897b12f225944b8897f07ba1ccc2fb890708b2258a324c0af094e39840ac8089033e27744ef89d713c61ccc2fb89071366116647580f30d960cac09044398a6614a43b986b90a421c021d0c0af094e180c59187970b62433c3b985330a521ae460b86bf0d321cd409f85c902b2008c04192ad11a213b41d0834f0cb623ec443869708b21fb4266904b0e250f360578775027e172401183cd01064ab46d8843914f625c41ef8733110a13b21e6c0af0c06129c3ba8f950aa616c42e4849d1cc2018446d83cd01223bcc0f892910f961f3c46085ff0d3a224a1e6c3cd015e129c3018b230f2e056429084ab02464e145ef80d10c92114246dc97911b602246d889dc8eeb02bc253860316461e5c2d890cf027e17242738775123a398c4998e1b0122393c3618a79153a25e42dd83df208a1cca499c49d00ce249e8fb869f83e21a7a48ec4a7015e2c8c0ac85330a4212ac29487730d7e24741a59384923b14cc29487730d7e056409080f3015e129c0ac85310a42048c9b48e3903d6260c068875d27151dd605784a70c062c8c3cb85b1219e04fc2e4852100464ab43ba87018cb6300a34bc0af094e2c8c01180290782064c5b5831e88b3008c95682b7015e129c3018b230f2e16c48678735027e1724255897b12ea25fc34b88ff210e1dc422c846108ca44ac62a870112d22dac1cc8401040523ee0b8817702fa3fbc4b143a194f625c453f83df0e6623fc48490870f3e0e843b8477589ce14cc29488db11f629ec4b883df0e6623fc48490870f3e06840b881751382463439a8159189e28240af8a7f0eea44aa47dc4e70873132454b897707be10e43994797815e14cc25384ab004614a4254872d0e561b7c6ea93df08b637942da879717f6180c6ee84e719624ab415b8da10d86236e8358a788f2f129c25586df0b6a116c25480af1baa148429485d5035615dc3caccb109ce3772389d1e30341116e52f80af0a66129c294872b0e524f7c52e8a6507571a846f243a9815e129c591436995321a8c50a40af815e1c4a129c54b273a4d0c26842018a9623ec2b6413d86662842057c253015e08043cb813c84bf0cfc82042538a4214a447680af0402486425684ab027a197c32c878d0f0a17642e68c7b04a61c6c92c90230e6a1dcc1d5825f075229444ef8a9d12f629ec51e8a9707aa05dc1b4911908b609ac80943a9827a197c10083a913a62744209884e87531bfc12a82cf095223c438d813d0bb21964270861902b214c400e802929ee2404448875b0f2a103463f839d02ce034464a8f8b0e2e0ea4079832b0ada420c44b942910d63b7a12fcc7b015e08045298a7112fa27845518a7d153228fc1ec870323e605dc13583692321094e05782010f0a12b425582530c5e408a129c253005202bc09e82010f1a176400e816b0f0a197c27092190c3212ac254825f11b6089c04d90590ee623c42b6889710d612e402080431e0d094e10080af04a5236e05785330a421a4c09e82f7215a1c5a46bc54f0aa23bba462c0672925080609e8159040202bc48c835701a21c5e0ac85210a5223b45254201840204f42eb80af003a00a4389891d02ca357c215c92d0a6610ec2154713815e483a1d5c0af12310e861d581a0840308043bf83a113410ef64ce8961028e26421d0c20108e60e841de8231015e14840ac8533088b102c34943bd815e0e8410084730a66148486683bd0d2600740148c75088205b21dec13d02b202b41d0820108e643341f487290a4212ac29481b111da0ef409182f72709102e2208fa2874302bc1b3c1590a6614841ab869284630074014816b0462437219cc987134e26c44d7898d154a2ada100c13d0a2a0ce40ac80af027a15d42ec85330a421a4c1ab868d0c5e1ba463a85290cb21ae432f81230b9a034417b82010642) (ReplayFast.packedGroup 6 0x76a0b8c45f02b2129c04f848d03e210348e5810503c5054e3c0877f073225f44bf840d212d04f60548163005612ac25485c702e2025c0558159069e063c1ef873312022424448879f034204f44df820b148a1e043bf839914e229cc206873727d504f609f8097005602ac0ac818f0a6614843818147027a260c0a989b8827b058c25584a90056171c0558159069e025c1ef87331202224409e85330a42082c4ca8a1b02a7534c5a68690827b1e043bf8399081a04f44d79097136104f6206842f087a28649f48a2a8157025c25584a902c6057c01585c7078a063c2e7872d02b60ea405484ad003a008c05b86690cd6558c7d583810d320564091809f015627144d9833b03ae26da055c09f015625e44b7897f12ca26a4235833f11fe25ac8438781272a25f2055c09f02b2048c10580ab0732081c52789d301a20992055c3dd02b1025e25584a9015e058c0af802b0b8e0f140c785cf02b602a40ac84a7003a008c4e3897b015604f405b89df012e0224ab18319041607ac09189ab14a238e40ea8398827b25ec1e081590a6614841a7820b135629443c08231088902ae0b1802b0b9e25ec0c789c7095612a42e383c10e5a056c1d48159004614a40818097041629443c0877f06b2218c5ef811e812f058c0af802b0b9e25ec057818f138e129c00e8023016e277c04481f11c3500ae0b180af00561dfc3bd80a90bbe056c1d4815f02b214cc29084a7004614a42548097015604f40a9866b034a069c068811b0206060c72689ff215a26120d3c32b0efe1dec0ac8531095a12ac011852900520bbc08d8103115e0734811871b132226bc4ca89ab22d226320d2c1590246027c068820682a705642998531004614a4014835502460484068810317de22bc35e8479039904f6055802b0152177c0ac84ad09523eac0e0834b0cd2198412689428157058c015877b1231027e05784a70952393c7bd84e71ef1025e0b1802b0efe1ca405485df02b60ea40ac84ad003a008c25480ab0cd23eac0a980972c2606ec0d28dc90eee474a04bc1590152177c0559553035606bc04b871b04aa0e6a04bc153095212b401581590152177c05586691f5606ac04181630efe1dec0ad81a71a0e04f404b811103b6027a04bc5290046040c0578159094e025c66e81d781a2260a09ec1590a520cac09e809701a2261a0d3c153081a12a4256802b02b202a42ef80ab0cd23eac0d381630efe1dec394815b075211fc97382091b92042c3bc8735034a178c430813d271e277a09ec6cd027a293a0d2c0a90bbe06ac0158729032a02bc25383a11ef9054e25484ad0056056405485df015619a47d581ab0106058c3bd89191f46027e4c3844b135e26ac12381f4805702a42ef8159013e02acb13802b02b60ea45f2409f8056056c1d4815f17ca02bc25384a90f2a3752015c0a90bbe056c1d481590a6614c4290802b003a1e1419c836106b2048c090809f28762c5c1e4839905e252b4217843d0ea618dc130409f82b2007401185290052069404f816d2202075c0a98cb502050d86254815b067202a42ef878507d20ea400e80292c4e0d84ab183c5077e06c404f816d03ae0d9c86641d782b2125c0eb812286c3056429985290d7e0d441ee8cb486731e1405485df02b60ea40ac801d004602acb1386690672194482591d2867306ac0ac80ab015e1e142408195095a129c2548fa90672123c1b08f271efa43a47a6844b042a07543fe92e51d610ce63c281590656044424b81e306710d860578785034e027c0d58159015612040ca815b094e123c20683a106c23c948748f4b089608540ea87fd25ca3aba1b0c6c3153a289c5508361153d0e860ad83a9015e057c25380230a5212a47bd8f131ef224cc8e58d210206479c74e438189562f941b38be120b1081601d929a838312b42548fab0409061e3568a110d5a283450b416381521c820afc0a9095612a42ed80a914aa29843818a5f02c6116c0ad872f075223fc86790870e6a061c7ba874914ca28c40af8465140e0e043b841878a6614843468a6302c6116c0ad83a9219e1cd40548a5514c21c0c057872f1202224482781590a420074255802909524e142be875b081a26647d1813f0b4a161452b85cf0b8e05ac1da8c7e82c7298437e872f1202413c48388a30dfa02a452a80af003a00a40b1813f0b4a1b5c2c28a5714b2173c0b5871b0c3e296a0b1c6e708b62f940ad8901209e298437e80a914aa02bc25384ab0952058c7918f250b4a152c2c28a590ada295c44a85cf0b8e21d44b68171276622920b1c907114605645318163081a061c50e842113323e8c4f841878dfa02bc38d8a5b0c460894a3c866a82c7148429981630e361a320b1ca630152295452c890711d6298452f81590e3e28740a3896d271e1cec39b8a3114ca1dfc23c8a430d32101c36389d506562d3a054c5330a420f34054815b07521e5c25384ab219e16d409f81870baa29844b681c107be12b425587430efe408c5318a4314621bfc209873112022664815816329c628720e0c0a9030e17544b68a6107be172452b879714be056c1d490cf0e6a056400e802314ca07042fb80b713aa26f4a7888ff210e057c503838101e61dc4090846106a2290a0c3c0a914b1056e290852919e902a63cb80a902b611640c3427983e24fc20c3c4a7015e12a46e890cf0956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237c323860b279107d61778c7283af1afc320876b1621061e0c391bc81f3152c27390930ade03e44c0948f0c0a1c3444c826b0f624dc41ed90d28383013c2a382ef236a0aaca30922e837718fc34741afa12652142b741a9ac0622ea0d3c30d0d0245ca0d2c8a100ba049a0c7c6c3030506363ae9216830f15a433c831905d20aacaad418386060a4c16881a882e30dac1b6878e82c71c741f1839a82bf1124a6f415983ee156c94d41538e3a40fa0a8c5631b9505361be90710581051e00e8135009a23740e491bf04123e2c0c1818d24da0e5c0b2413d84f63dfc2748e50815f0544001814c815b019c2ab92c300064a72055c5b7186102a622e83d51951027e00e827f050a00b2015c35917b100a62738fe080471384a12401d805614cc2908029003a1964346401d805200743c68023152e007452683d900522a6437f85330a421a3490c87850e622404448809f24b21cd43a691230eb5027e0118a97003a29341ec80af00522a6437f802b0bb225dc2e68a770e6224048278a2516ca174c5354029804600a4541802300520074057802b09c2056425384a90aea1dec54a8b2315362f946ea80ab0152155434e9337276d007600e809f00531cac014409f803a1df40ac809f06a2061c0b880ab17c9027e00e8767193600a60b88be4803b007429085330d1a00a4011802b095a12ac317865920462a5c54c8a2514721cec20b938e803b00ac00e85d90f0500762998521003a04fc34987830052051c09e401d803a00a61f0842a803b00ac00e85d30f0500762998521003a00a40b5868d094e0d9c0578f1300561454011802b015e129c71586330cbe1964784829313b5008e0a985330a421a4c0a980ad0a66148425684ab0d1a1c6c0af92590e6a069c49683e10f0a408c0118a9f149e28ec20981a4804700ac0ac8153015e02b40d3892d07c21e342ba85210a661a3412a815f24b21e143b984a911e21cd404f84e1094e008c1138f5d02c603445fa8ea4804702b4290853302a61a3412a815f24b202bc0d3892d07c21e143b984ad0e3612ac811802b02b21e342ba839d094e197c2988023005212a40d780d10376073c7c5924501e6063c0e08f931f2a2cd475841c18c821a8c1b48a03082628120c7c0af094e063c73141bb82b2054c05681a7125a0f8425685210a661a3438d84ab0f0a408c0d780d103bd06be4ca8993082626ba0d3c0ad0a4214cc0a9868d02be496439a840d0876111c0b141a582a62a7454f884f149d063e35181530c8227341b4825f1409058e0a989ab132a213c4d7415f876e10ac90c4153815a0dbc320876717ca0edca6f863306e2328c33140ad815a054c0b18641015e056429984a70a521d8c3b3817117ca3dd49ef8de52be2057c0c34171815e1484253852911da2c8a0b1c02b003a00a42e9891a82bf0d4464d415382a6246405685210a661a34015801d005218bc0af816b0bb21e341b384410dd243320afc15f0ba600aa056c153013e00ac27080af02b214cc29084a7095612a40568d3f1a823c8c5f293850d1a03443198e7f22ba057c2ba8f371e49057e0ac80d102be00aa056c153005605642998521015a1a4c068814702bf1e341b38716828f00ac2e98147145647340ac80d11f46102c0ed840d086e286c0d9911f1431051e0ac80d1028e29bc53887051f46102c0ed840d086e29140d9911f1465051e01585d90e22051c4be8159005617640688fa30816076c206843712d606cc88f8968815b054c54687670ec61d7404f81590a4214a40f180d113d227cc0a380ad12cd054e0a9802b003a00a40adc16d0bae05920a9c09f015e129c09e8beb1e4a02bc25385210a6634fc6a08be50d1a18cc784802b02a6145471541538056138425480af094e3c8c2a5856d11321ec400e803500c2423c86b8e7f17563c4a09ec4a7095604f41de84590b6904f62908529027a1d743b180ad91da00ac0ac80ad015e129c59190cf07920edc0d8413d8056056405685d90a661484349878d0f060d9c2398beb02460bdc86640ab815e14cc253852927be3792054c02b015e05642538ddd0aea57c204fc2cf06e202ac09e8633013e02bc3b3875d059e14cc25384ab0a5202a482c881b076e4f7c6f28d8129be08ac4ae86a1145904f61678918815700ac32f85330a420b3c349809f003a02ac12c80a88157277432080af0a66129c294881b17ca1ae41d589e2815302bc25382d71af9027e0578767094e36dc6dc8be4812f33347e6402b82be056c0578163005616dc05485cf012e04f448388830a52063c011809f020602ac0a984eb0a961cb41d48159094e127400e88c51c36415c6f880b71dae04448e58be51f762d8c77a4153815e129c25484e728623bc2055c0af094e13b4a188ef2813f00ac25584a90b8e0f141da815b02b202ac1a7809f0106048c6c282ba813f02a40af81630056173c04b813d120e220c057809f09d504f64d4873307be25ba04fc0a902be056c0578163075200ac39685cf095612a42e38097015605641a7818f094e0074014813d12f225bc4b18703135224044858891206a054c4b583d912c205c40b581a5034e03440e88967067a027c0828cdc834f05641a78123034e41844b341a7815e129c0119057037d0696014801d0a66148425684ab0ebe0a9c349417192c625840ac8171067a259c0688fa31a0e) (q (ReplayFast.packedGroup 6 0x8643e387cb0f2243044008bad0bda0bdc0a194ab1f11093677a8c6501ca3e22059d14d1bca01142a38515020a01bca3e90e1281253840598f27054a322c7c492e709160df40e28b0a812f45342508897112a227c402824d0f8a208428a914d08a2116c85e809688b70114082806f29c202cc0ca8215091642f47c44451a29a12841d38f68812f025c77a420181aa152c10084510ae22f2470786c31c0911462b5812311321ec42288e9d1c0a150c8ed84e700c216cc73e4451912e430422884e72cee3822228c8990f620bf40148e091c1e14243618b2885fb380c74980610a86476c2d98e7a8403481c1008bc91c9e30147314201a40e128444a8201049b0e9c7be420184023914273824c840322643d8889710420802126c8990f62227441c8e451ed2018436185b31e123194a958f5c840300a485e8e6281ab0354100867909c615ac126845100864e7444b889510d621d425c84b705fa047c28a84e30c325a54a5b8e6b0f360164330864104a50bf62cc86190cf2152c04d856927be14544798dc90cc24b9c17e445189c65a549ce8e7b112e2254435845108b34cb4736445190ea334c66b8cd90a2a138c2a5809b00de512c2b4924511a20a9499b867704d6000412984cf0c8216dc00a86bd079603cc8c1426b897212dc386859b18a1093633c84e304d6010c12641858ad24f7c0c2426b89c65a541358f0528fa4cb4769426bad2a1454271809b04d600042288d35030a308c75c4451a73a225443a84e30a96000426785b7112e21ac86085150cf206ac22892750969114630c84b30897496c10e426ba73a225c43588532d2a151c28a867909c612e425b8619296e166410e8fed059e0bdc1358d35030a3ae2135c75528fa09fc76a8ec7091643120c2c045020a0612100c0d504d6138c225845104023812228c04309c64e7444b886b096e166c25c861b0c3a227c40288990f622254b4a856b02463f8c6408c8508a210343b393370cee1e9447f891113521d6c59944518ad6048c703848b05ba437c10a8175114a0be457d444b81f2380a135c44b08a2010c1354451ad2a389407cc03701f1112e271856b18ca09ac0008003006e010c7218e41273a094c44b889f0c821fc440290df03ca112c5e68e15267a38ca225cc651c8615a4606947b20a6346c71944498eae2d5a13fcd6522020f94a6f426b8cf2138c126d39d112e430443584b90c3206beb22821c81f3138c9ce889710d612dc25c870d11321ec444a8875035e03e206ac0d504d6010c020939d112a0934aac8e98849b145427184491e0a3c3c13f86c3049a3ae2224d39d112a1f14a3e84491eb64c5c769444998ca4e7444a87c5113a20e4224827f0d8654ac76a4449920a3b72135c0d509c64e7444b886b097212dc9a9826a844701bc92282a50a2a23440d58047026a05ac0b3802d03a6088c810426b8b3218649ce889510ea5a54271854b04d63a140d5851505fa1982150c739237109ae2a3939d112e1864860854b0942091642282450be109360828b2881ab152c06a8037008601047208e4b1c4a380c36182a118ca227472188392a550356271939d112e225443584b90c3203549b58449273a225c860854b09421b0c70788450be219b412641af89c601849949535011e067c302826b1f4a1b0c9b840d5a73a225c4109695035e4dac06a8e31217a389a06ad39d112e208406a8e05217a383a06ad39d113e201444e8839112e208444a969501aa1126aac8e5481ab319485e8cc719863974245945d220a437c10a8291051603540ba87e5034106be271939d112e21ac25b859b0b3e12e444a854b094203e47258c99193a112207cc4e310d612dc2cd859f0972152c250806101f2523c4c0828f0e4a06bc0b88449a8c62112223c5af035650aa21fc50b009610fa200c4012479111616d80c8887f16bc0d5909b01723444128816a8487102c2f4401d803a090a21ec01d173110ee00e91a4832300740c84275803a09d20c0c01d030110de00e8ff4885700749ac435f803a0d7a210c01d2155102e00e8744881300743ea4407803a14ea1efc01d1f3100b600e802c83af138c33c8c6b063215a40eb43dd803a23cc03780bf008e0f749228619225619840998ea887bb0074023806f11e64914144912b2b1a08da1eac2f30c110f36179957c87931384af943bf912e0ef63dd882115e50ede30c83a087570ac41cd83a9823e525a1d0c2b12aa50e6e03795d8872f0b5c8b94381a8f256ca13ec9130ad219e435e8c0d04fa03cc829861126da073a1b8d2fd228d0a9e18081bc84ff154413f41bd87ea07dc93787c70fe2208415381bc86db407c0a7436b808a074409a81ab11a249821b4c04503a204d40d58d1b1f1649821b3cad512090d860d58d64867b2eb43e343398ce60c0c16994c328fe5682153c00f05890a168d081b884ff401c9aa82a084e30fd410c92da84cb13845d34261a7f622e212fc01d243e151c7fa81c3284109663a8840884ab00fcab4424d8eaa0872123c67307ea2c9490d4231aa2e05f601a8061094222540b8889502fa21d4392953484571cacafd420ba61a005c2b4810704ae036c29293de841300d444b8895113221ac3d884b9096e023c1148c3e840f0b5c0d3417d806a01842a584e70942225c44a88990f8a21d43d88fcd21aa54d49d9808f04e2119c0be8295109a) (ReplayFast.packedGroup 6 0x150c31891db25ee2edc70381e31bfe16b41be839d2cf5029e27380611792225444c88750f6254d417e8641006a31ac0478289014e308c73941bf813615ac0df8c871c06382470794eb0a86476c97b80911c0e078c6ff85ad02360df41ce8ab8837f15ac27380611792225444c87c510ea1ec4a9a82fd0c8200d40478289014e3ac404893171ce5064e2718029028606fc9b581d7032506fe271856b26d6383c0488193a65a37f2076c59909c203b20a1c1430a8e0bbc04d81890a9612849038193037e386c19e929e837f151c177938b0eaa43cc5e441438a8e0bbc2a584a1240e050c0c981bf1c360cf498b8e62837f139c0308bc9112a22643d885b31846152c2b58ef51d7e31945e68ee922c23b2a0c9c5470a9612842719695273a225c435936b0326010c5e941938ad63854712933d179a38ca0a1c54705de15ac0488107029200bc02681931cc6050c79341938a96128467b939c8317225c44a886b10ea12e48a184d083130bbc105418589ce018461140d58b32359204bd3a50eaa1f32038c64b031100a606a80970a9600a48a68071030a062c7398c8f0ece4a440f887cb100223042ff876b0f0a1204109418b830a00a48a680711d3a3a4c28a86790a96026c2b5806f0ad209f48ae8e7f0ece23cc6e4818b0a4606fca2383990c3218940c984810f0a1dac168857304323a240ed80fd0d0a02947d58c8883b7079440b85ff06ee598c45f41bf813614546e4914d19c619e447992e71cfe45742b4806f017e3a4c2a586890cd6133433082b91226086421180a501fa44cc74481db037e2afa211c515087a06440168e89203a177a1ccd14d0ece14546e4867911e615a40378ce31d26152ca2386190c5e18940c9801905a208641cc856d037e3a2421182b9014a2da2211c5151b923224671854b05a208641cc856d0ae206fc7448423092a44cc9d8842f0391108e3c28c1d0d6e0cd461341bf894247fc09495e10fe6132c3c941938ad201bc67191d32256196c308843d0d723a6c744418b813614546e4914d19c619e447992e70ece39fc2b4806f086e4e2c34681bf0c5e18940c5801908461e147b08495085a064c32d8c0c832701bc6718515191202e40798c2d2762064c74485b72bc1108e671876b0e9615cc82c85e51d110e6644b889f2182202440285ed0d5e08ea0c5c09b25ce14548e98537225616540c595ac84fb01bc05f914d19c6145433c809b008e491415288f3225604cc9c0802c837f1d9c33c86110d190616014914d00e23a74752818501ca39ca0c2d14d1d4a3a7424581bf19c63a4c28a8679030a39fc0f1837d11e6372417c8b8717060e64ad7418580de02fc8a68ce30a2a19e404d80470356512c92288d111e644ac0999261005a077c17c827c80e314548a68679013606140388ee10587019c0ced49301674ac412a91ea80e330a404d914d0a2a19e40c280b300e2116c07282dd0916151c33c8d171a263afc1be845d0eaa1d5c3ac868d0c320e7c403880d1016204499b880110aa20d42c4867521be085421188a103de07cc0ce82c30fa20a2c1a0445d90b217c222dc54b1dd2019ca4992b1189a09562db8d74816730a405940718136145433c8185229a3194059825501ca026c8a685470a2a19e40c28c650356011468c8dc92b0e3b2c0e894b306d604d41b49457013201c4930816520a619ac1d895af08a31a1c3c2425598ca06ac0228ee900ce31942a382551e8248dc6b2425580ce152c2508c1125862dc40f38125001e000c3e387cb218220245d688010bda0b3c1098599067e4b7a059ced701ca3d72014c6790a96026c05980291d3a381497b87cd09ce08062cc80ed8eaa4e92014c0ed0a12150c31891db25ee130401782010052321c126cc03276908067018e7b0287066c99440ed9c1200a474940b38a9612842b5920701663d5472784e700c22f2401a8897112a4ca443a8199033654d49d98f130c8203b47708bcd267a3ce2076cf1318ca143441090c11b36367c33c85690d7a0bec2f685f104320b5c8ca82c50e1216143ab87910cea0fd4aeb40b3a40e152c04d80b3005203b471581431c3630a40728e568287481c0148cb1195632bc2a386790a96128421b8c291cae08640a1856d09c2561c71c85e70bca416410e86610ec641520a1c37d05ba122c01f8897113e43044048853108a20142f685f1047608cc21190df042a16743038291051630ca076d207013615ac6328e57091603b470d8bcd132e38e2076d20718ca395c245804d1962151c05e86790ad210dc0a1856d09c223ccac38e3903a252cc09a85e70bca10ac0e3905901da069e33089130059050e9038c651cae225c44f90c10fe220142f682150b3206546b295751c7102ce2a5856b1c8a139c0308bc9112e225444c889f0fe21f1443a87b1100a54d42d986411e1231947ae90df03ca02cc76b8bcd1ffe3cba059cc651eba19e42b486bd0d72414c17d82d31a363cbc9bb912e80532f249a78028812f03542a58201229a025c7498e9d1d621b0c5bc8570812f4534250809b012e02cc7aa8f7d02863b841268f13007e019c10c81a7040e4564167850d1e720754a2b424d80ce3194103850c828701142a38515229a0414a3e90e128120e9ca708f1305120b3c403850d04320952059c54b229a30147b480b3049a3c9c01f8ef500ce151c2508ccd1f9a))) (q (ReplayFast.packedGroup 6 0x2fc28a8ddf1bc620047df880f0cd60a2410c80ff04663c9c1bb804704464cd47a644ed8a9652e43dc87c501c2019c66680e685ff1d743c241d9865a099c90a832d04ce02ec8a68ba51992331424a92f70a8618c48e285ad0b4e1f340ec926284cf0cb405d826705fe3da2133c32d0176099c17fc6c30a961482133c5090812473c31884e700c23c3c85087bd0f624eb433540ffa9721ee499b86750f7e209c2f887390bda1c2440087c10f32203c3e187bd05be1624034853311420cdcae3812681770cb413382ff014202ec77080ff1b42152c7aa803b018a1efc41387b9111a1f043cc880f0ad2367c6cd8515092a15ac99b85ed0cda166429482d90ed63d8417d83dd0a663c4a17fc0bb065a099c07f84950a9613b417f4533843200ec16291950e8219d4a2a85ed0e121674444884b122e228c3ad861f073d14c607981fd2b4d14a603785150bfe17e40f285b70d0a4c0c7ed85de8a430b54a9444ed8a96026c2b485150d32372433c88f327be4b9c276803b29720b7ca2a87c10f7251143aa8839101e21d444693370b321ce415d85df0f0a303435f85b70902190417d85fb0bf213541a081ef03e61c8c3b8806b05120a4449195530fa61864aa444ed8ad219e49ef854b013614546e488f325ce1a646bd8d7f164e1f043dc87bf107221d444693371002209c2f685f10b321d5439c82d50576177c3c28c0d0d7e16dc240864105f617ec2fc821509aa0d040f781f30ee201ac1ed916485ff14542b58d191a2a3b5c01d94b905be1f043dc87bf1072223440088271b9219e408f85ed28aa16643aa82bb0f0a120410a82ff032a3d8435d80b90a3e3eca17fc48105f611bc6998340857714546e4876b0eee17e497382fe81ff03fc7278f550062139c2a594c881ff12542a584ed0a4252e43dd88970f7e209c40087b9111a1f043cc880f05be00ec2b5951728da138409185ed01fe51542cc87090eaa0aec33586690c3214a417d86b70f0a0864240823b058a084c20b846303d64a92294c68515c2436215dc2bb07d60f9c2ef87850a4b16dc67045219c8a00c4273854b05aa423a276ce1b174a3b5a198c289067e526c05b4267865a0cc48a68509099e00ec33c8c73094e0b3c13388ba899f473c2a58e411e0a139c5864331a29a0cb459a833105be2ceca2243318136142419844b5806200e48e78e248967470c00d8070895b300c37d40bb86ce0cb405d914d1eaa12ae01d92cf12750d9e033836709c20672254d12b03150cb626380288463401401640bb817608c41968e4f1c8218c42a1803b0cf20ca4346432d846202ec04d836709c20cb419844a78a8618c424ec7cd187212f2198cc9f1c8a150c318824d849a4bda196c90d297108c605d8495093a38220bed1c325ed02ee118869909ce02eca8b803109ce019c2a584a1112e225444c817d0f761f140b887b11ae64f1a05dc03109ce019c2a580bb2a2e225484787c50662039a05dc03109ce152ca4680bb105a225419693d48463139c34c84950462125469c8e93092a127633c845588aa31ca118c2311d1d12560618097898e025a247d0f328d911ae97c8e3086e3122c16990c4864b307c70c426b807e4c4a129c045020a151ca7081dd01b107060338370812f025c5bf8028830b0bccab740f98c6656a204bc0290382518407c81850a9619e492191ef09c2166404b418580ce15ac0c28325184503e601481c128c2152c07c8bc9273a15b470484e1248503e601481c128c208942a582531bfa139c07c86791ce61f3410091ee84a700a40e08187112e430401481c104a619e48f78c390f99094e01481c128c215ac0918569113e201444a888d112e21ac112854b0942026c33c863327be123c7048c81190a0c94b4a8dff092a0abc9e4867704d600041298641181a1af43b5846b23e1125670285690cf24f7c2b5812311e6008407e81e521be1164703448f838200a4a30856b024615a444a88752a6a1904606876b0cf200549ef8633111a152c04d866304c611ae03b956d01f910f617d868487531adc3c241db842e00b20e0c02923a200a421e81c10752019c250892700ce076c75843a98c66089473996951cd603e46fe82b107520ba4b2543a98ad60ea222dcec503a23b420e0c56b03820bd4319829d009e02f415890fd1a0a573432b8666838340340e08120887b10f48e88028887b00a421e856b08b611ac04893531d3a5a24602446b88d63ac222dc029087a08942508bc9112a0e9c07c8eb088b30bcca23443da17210f42a584a10c66116c22c939c887b18cc5e488970a96128421e448d87de4ec2235d6951c1e0e6c742445f9c7e2efc72e445b8a9612848068633020a041c7318e4f0d8615c422cc897087b4304422866d0be21d5434a442f8c320e7a216c20b1c89108e3f881b888133da48a68e4a873307141a942fda1ce3d32160c2d706fa066c554427d873a57fa088c3e10729035e08880d684173b5c0858f5481af0bac0ea80d6829b00fc16e814c83b7138c61141d7801e0b020dfc3190455050e09a91bf0811035633b8844814f065406a40298052029c08592f9229a050c647914d02164be40a18e730a2a02cc4624193832a4ac20c5c0191f1d050e15b810b25f2152c2719695273a116402185150316016403392451cd5029e01481430326026c0df80a7190e380c70494eb0a12) (q (ReplayFast.packedGroup 6 0x17b42f893370b32167c2cd87390a521dac10c86750d7e228417d8921058a0dec231939480d701ac0148367049a0dc41e483fb240e3dea1fdc37107925184265803f00ce155c01484a111f20fec3e492071cc20a4c540808a8793168402083c904f64c8a1e4c67912821684860886b22d618642254371a8c200a478b8f0d1c5e0dc45558f2486e31394976424d80523a840148e0d1d0633bc67983711d5e150c318850904990dc60198679005216841fe84e51d2e182c319851f0d1a1d541d643678a4201aa135c5a127163fb43aa861919b5053607282268257097c129406b879201ac095814d06e20d9c01484a1099600fc9038e611e963dec0308129052609ac3d7819b01150d9e1b884af005211542d183fd09ca0d9a2d1c5a1188e38f222ac029260a39221b8c67900523c5c7178f0106e2481c792437180523c3414980610a8e13947f184950f5e1864429821d0d221d5417b8371044d0536095806b079219e40148e7719e63a846778e831d2e383405f856907fa3abc2a187cd249e102c97b86ef238504ae0358029229a04ac0a6845504a63bca22ac5a104a6311c767414d805204ac0358e8d229a00a475781458b42311a095c6791d863a0c05f85690a8e0114082840729c2168a035c3c900d604ac0a68029028a387c98292071de505162a38679005212842b4843727be17942f384550996481c7308f7b1bb201841499059043a1a443aa82cf043200fc0cd808b0f5e430440485ef028a09aa265c029240e3d9a22ac54700524c147298cbd1c92416469b821d0d2222e43aa82cf05ee215c6c4822687fb13948a58fe2829b00a47068679260a1154757412b818219e40148d4f1a963c5c7618e831e1a38bc2b48547080e17942f39059043a1d549038f251fc622dc2f8406b879219e4014914d0cbe199c0358ee51cee3b6c7798045052e1684113837d09160b7469b845d117222d43aa880f0fb6087430c814c80d745340d986990052128412f8ea119da33c474b8eaf007e16842a98d37117222c445a88bb0f3222343ed886d00d220148b5861d0c360b4410c8daf0cee01ac3c781250256228436e892110a20dec0f281f30d0a0bec16283ef07fa071c20681e286f717fc10984870ee103fe2b481e501e603fc2ff406b911a154c01f800900d6132c0a785fb10920dec30a4667a29a199c98e8ef28ccf453412f931d1d5d197e7618e8304bf041412f43c9805251841e48e0d00525184741865f23a23aba32fc03300c218cc272920d10d221cc43a87b70caf47d404743c9805251841e48e828c97116411343c980524534a308eaf05620f2498e40ad805202b4799464987ea18da323cf25260e3982307c60f1c5d18fe090900c8c6f079c14246238aa617fa30ac1f31fb117a62f486150b2a00b2226c44d20b5183606081350059182e92f95908bc7378435e45db81824bcc20345d78aa655da2d1c569217647840e181dc8a97007c0e344e785a63dea24ac037245a12e21b3cf170fc23dea04bc547281100a601491d1012e2cd42d184950bb60d9c7278029268e4cb224ac49509ce152c8468096892b168c2ed8e1b092a00a42b58091030e398a24ac097166a176c2eb85a3012e386c7278e5705c203243e087bf0f7620e440088970b46025c72782e1005212542b5951709c257cc144946d0d8610f473145dba116025a2ebc3cd005116ceae6809f813e195a2d8c2d516391696033949e8b472dfc014459d85c22ad221ed0df0916079421e83408b0f084c10a8175034115f62d1859d055a3f622bac019282d15be33986b08a7718d425e44cf83ca4ec225ac54321b51026707810b1cf101ce1678bac8053131c014908b00e502ee7f982d9280d01ce59a80bb00e614ec28482c300e602ec29d856b229a385425a8091018a10243df8827099d14ee59a832b085a3914290c515058513b68a68e24899f142433c84a680e712ac039432da9d222b214cc06116b101ce039803b2a0d09b67fb80c480e702ec59a803b0a9601cc136810b1cc603142b4831928ce1ee43df8f61104e1dac446810b195e32ac19586c711d217b42f893370bf21c2439c86750b722222136c073065600ec2a58e1b018a0adca3387c10f721ef43df882704320b643cc880f1c36344c68b803b09421b1c644955311d2239447386410c32206444885ed0be24cdc306934504761c4439c875b079e105c3d28299058a161c1364073807615ac26386990122386c06282b70a2a1f044078c892aa6558c30c80730506491475f82d9073e3ba41769612846b0df405740bb898e02ec01442238942088a05dd08b017503fe3b58f608177125407f80bb046a3a3c8a68e05006a0184273854b0a1218c4330866b0c820a246aa91b1011d099e9e49470846b02ec07f8235099e03fc11a80bb007602842a192f70c62166459a80c5194a1efc8e288272cbd08d68a680ba84471f8c43a869a8177125407f8e9d1eaa00ec05d8f7d092a48cc74e40ff865a099c90a80fe83b30df455440ff83b202ec1968267174a398c2a594b90f76225c16f87b90f8251b42768ef500de377c6f187bf104e2004446880f0bda16641118619046a03fc79342358a2a06ac02385df066216dc11a8d6d06ee3d3409a816a84470cb4133803b03b202ec5d28e6329721eec44b82df0f721f04a3684ed1dea1efc41385ed0b32) (ReplayFast.packedGroup 6 0x18cc13d8e8d0c9603043148cef1d4233cc33c80e51cee15a414c8eaf050e15a409a8cef19e60eac706812309ca00dc9918599217e44cc34280fd00ee47c213dc029029a18cc325816b0052561c750414d80520fec7ac8069239e3dec021814d04f6394c6d4837118ca089c33c8699264616642cd859f07fa3cf46b2910104fe0f9463f821c87fb154c03084a12aea0fd43f983ff0f6221b443c8677011e12e45ab8d5487f701a48e7837118ca01342a3814d0cf20fec0e894b3179a03c42b4843727be179c2f29059043a09fc38a88f30df610ac9fb80f31a350fee034814d06e200a463282270cf200a416983fd07f6561c7a543fdab0e3cca1fdc02907f60a4c2728fe317b61ebc30c81afa18206ba1fdd5871c790dc60b5814d00d219e48e780291d5e3a5c706803509ca3a847f187af10d612dc2cd87ad111a21d40308293092a186c30e8ced19e204fc2508553276635542dd864128d239dc2b486b90ed6086406a85ff0f2204c644581eb026105360a6802900d205ac750851528fa0b0c772414d80d219e41b880bd18ca053412f81d1204a515c0a385e70bca4f8482c821d04fe1c5437d8515275505361b8806928fa00a46328227029a561c767414d86e201a40148c6502990dc60b5806906e200a46778cf307f6059e0d58515026a011c62981d324da059c2d4905927561bea1fdc515008e089c0728e7700de4ab430682a527010dc60148e8d1d2e4534757804319de33cc33c85150a4239dc037944b255a154c0f582d111e60f748958807111a03fc2fd83678b6e460a118c679080e17a43a3874b08721a320b5c23102d50a2e83a957482d705ac0148e5305163dec2728da90d32455c78f928d0f721ef43df859b0b3e21d43d88827227a154c2f893371aaa1ce45ab428b8c620fc4034417987ea30f20b8c90d247505ae0348029239e05ac0bc828b02e21394036803d00520b5491d8f110c0241f43dc8d250e1a166caa89336851700a44a98ef282f301a40b591cf02f200a47b382d51cc2455c3df882710021f0441c8031018617c43aa83d5044e122c21e821501120a2a0bcc03d24761efc41387b910ea0b54061812302d61a640bc84e510ce49a483e828f0b3e0d9a0bcc06d005232fc7248633266e17b433a86770b3e166c3d2955111ca1b14598416b82d652e43dc87c5239e00a40bc89051de505e6014922702e33c4470f416b8186048ca5c87bf104e1ef43d887c1101e0b7c8e7802906e201640b88e61052608f40ca8017003e00ec10c816a82e301640149227197e52e43dc803b094205c43df88271002223409f869926be154c99b85ed0cea19dc2cf859b11162224491837b03d605e21b8c56929721f043cc880f10720b7c01d8699005203f480182fb06e2398410c9195052619d49a2823306861c3c362861f10b623a21b8c1e529721efc41388010f821e6416f802900da489c65f91950cea19dc2f885ed21be535a118c23100520dc42908ee486e300a4118806907363d6416c813284630dc41188069229a030c01483ab1db63c447b3437180d208c4a5c87bf104e1f0440782df0a2a06ac10c803b008e030c08f82a181723444144816b84660ddc8b1816a846301a48a6802904620a841cd8f66854301a416a94070f7e209c40087b90f8220e4036823100de030c01495d9248a363414485f1266e17b421e86750cee535a118c2d50267086409941a7a9721f043cc803b05aa46542488675054104ce1128047017e01bc33c856927be145492288d105123edc30c81330d7a3d84081891308fe08c2099c06f11a2011c05f842123e204cc0d3436987de0da214cc5430f9a47bc20585aa849b01bc1588049050e474a035c515063a0c6c973853106e101a60358679005201a412683fb21421efc413829900d2254c03543fb80523c5c7928c73229a0b3c717890d216d0936126802900d201ac2d28f16849b01ac788806980d619e4014824d21421efc413806907f60a662258f7a80d30fec03483fd04990a2e014828b0f7a1ec43dc887508aa3d9c72485530531115601491d11cc2018432b43fd80d642843df88270f7a1ec401c867900520ff42258e6100c252c2225c7cd0eaa2cec2f943fd80d6030c09190a10f7e209c3de87b10f861ee401c802905160ff47308ddb1bae01840cd85f1266e1624877808b172a0cfc59843fd8cf231cc3e682cf0eaa340a145c6330c623d9a034c06b049a42843dc8fbf005245341fd8ef300d247fc7a5406980520ff416f90a10f7e209c3e0879901860a2c30c8068851714548a68dd91bba19e40fe82fb063a0c6c97382190a620b141f783710a465992034c02907fa0b7c8a68dd71bb642843df882710021ee43e0880f0f7a00e42f8933700d21ce49a2867505160a442be85ec87fb45346ec8ddd018619e47b3863305620124143806f0a2a48740fe43fb80d6570412643719b0612a40e741fd8ad24f7c34281fd03fe1332126c06b0cf200a46a78d4b1e2e3b0c05f8569049a38bc030803106e23c942a18c730c621f34167840b018e1ef43d891d11e1a435c1e4c4e1098212cc25e4371806200a478b869909ca489c673923b10ce41f493487b9051e167c43a83679f4a574a126c02900d619e48a68f2516fe3c340148d4f1a963c5ca5c87bf104e20043dc888d0f821e6416f85691a9a352406186990aa6)))) (q (q (ReplayFast.packedGroup 6 0x4534778900b05b2501c3df88270f723efc3e0880f043255d47668371008e06ac09a8d4306210dc673a82d9229a3bc4a038eeb056e1f044078ec12c6e0e7a13ec27d023e01a416183710a2a453401d80c70f721f149488059200200ec1d480c70f721f14ae08f15060209e21d4c03b018e1efc41387c10f32203c7bc8dd31b9e3c8c180853286e301a48a68ead1d3e154428a8c4d033a168402c90011d0109f613e835785da0adc24b876719120ea4b09427d84fa01a40f0803b056e554c30c8551018e1ee43e281ed0f7a21b4446832b0136020c034869926fe54a436388e912061fa444088ab09d6574425d85990b3626a42de837106ae312c6108c490b9e2d441ed81a086af145415b96272aa60aec1ab43719782078c564427d80d20dc40f08515056e554c31783e50d1209f49228059033909f675381e304fa3a021f2c515056e589c04d81f12aa63224753855107fa0d5c82983e503be3a2c10190e487fb4534756849f175a2ebc3e38e8107f75934948435786ae11421f2c0c10cf21ad43b99643080d0dc675385151782078c1c0941d1d01062e02381ab03160c420e0c5a103824822188c03b18c208ec2cc910685870b641688e9e84f7011414b4269a67a3cea130c2571eae0b4c7af425785ae0b4428641e183c23a5416d8f5e83c30b6488941b99de23de47c282a71e9106b687a946c82df4f3c78a414f8096142c2d384be81cb16841be8d45029d02b610e95530eaa0a2413085f280d302b4a3080ad00d20cac0bc81890052039476d8069065605e40568189005207d477992f91c3e1394021854705de19e45e140e5815a30a403380ad00d20cac0bc81f503124be401480e5252207c432387c7179a1fc47a58fd50371039603480ad065605e40c492f901ca2f34056854700d20bbc7f6861925f200a4135860e81cb00a411380ad0a8e01a41778fed0c324be494f87c70fe221ac0728c09005238f41fa814c81cb1394aba8e3c815b01a401480ad01ca05bc0c38e7682df02b403482e902dd039603480ad01ca480c213818716fe046a072c0e5015a01a41748fc7005218cc3048acf055643f4af5818704d2415c9229170826343e404240e58052089c9688444815b00a403480e505da31cc0568eaf035a39dc0858e0d260a1394030856906323d843b58c6b0c823a5c0218ced19e212842a98d55043221dc43d886b01aa1e4442288c1097212dc33a85f90bfe18742cd85bb02610706ab985f4835b01a407282ed02df07c42ab806725221f2c46085ff0ed61f1c2508679175a0b0c28f84e102dd02b605680e5035a00a403482ed18e607043df88270f7222343e0880f03c209a4034856906323d843b582ed065605e4115825718d6154c2f685f10b321d542fc80ff0d1e31b42db8fad2c5a196c32c85df00ee56241ad41e1821659240f041ad835a03920e0d489275e3d9a0d6c0670aae038403482ed18e600a429081ad00764a4a0d6cf67064e3922056c0e5015a01a41768c73005206b413483190ad23d843b581c11e963d9ca44855303d64cca0e0c76b05da00a401e80c50f721ef4446886d03821394b238fc88383175c71e41ad80d200a408585151de63b3c76d803d018a154c3dc903905b222340ca944524ee35b2056c4ab01590396034832b02f200a407281ad1d2e01c40148ced19e206cc03484a11d5e010c0e08e77063215a4635810b1ec21904706876b00c2139498285532646134410c859b10ee21ec860886b0f22211446085f10972181c2ff81ef0f55070601482271d5e010c34c80670aae00a467682c303e24a4446291eb09c214543e387c90b72167c70690c110f2396c62185f1089213420d6c0e500d20cac0bc81ad00e319e43e686310a86476c97b850903c6130400c801b252a01c42f393e1238506b6014822705b600a40e080e500d20cac0bc867906e21f043dc87bf101e223441381e104d215a4635864106323d843b59053035a01647d681e50c4506b601483710f7e209c3dc88750aa6134426a85b7035a3d9c2728e48835b13842a9856927be223425085ed26be23cc2ff8599024a07942ef81c718b206b40f142699de60c9c70f41e182163b6c77985ed007634dc042859909623b0c10c823b026a06ac0239106838300a403381c12c2a150c8ed92a704f5070601480672c2a4a9c1b8416b8c62150c97b85090982006400d80710e2a470c3a493b081cb00a403480e51d1a3ccca4487b90f7e21d441392cf1d9e31ac08586411c7a154c2f68d550b32139497b8f4a829b155c033863681cb077c0728029044e19e40a68e970432154c1fa82d72aea07ac3fb87f50fe21e643e588bf058a43542ff82fb1cee1dac2b486be829b00a411380690cf21a64b0a816b038202fc18c85691ec23ec40a685430c621f3402a924f0986102c89a414d805209a41b840e583c201a4014869901ca053418c85691ec21dac7d883111d06154c2b943118052089cb0a827b04d31ee47df832b07ea576c0dc8bc715762e1423386c906aa23945b7882b04d20c421b8d407019600ec7b34299807600e4786427ba80e032c85b915d007600e427641c19db600ec9fa957482f3015c5fe414d8052089c0a680e58052089c250806701ca00a4b0a816b83824ff400191fa829b39dcb0a8e7702f23b0a072ce9716423a0a034c14d28c200a40b5814d00d2) (q (ReplayFast.packedGroup 6 0xbb43aa8ea70be222c47df888d2aea17fc74581e502d5031e0358069018e04aca5c87bb112e01ac03481c12a9601a403581c10cf252e43dd88970f7e209ca8b84e1041223f4a5c41c1a9721eec44b87bf10021ee43e28e1d04f251b20b3c6791cbe545c27084a6825739d470581671d1604ac0fc8eac8257059c74586790255059e0b381c11d5904aea57812b0f8e138486084a6838319e43e6855119d6026c09584e1094e22c447b816a825741cc85840c780d601a409580c700d207042a6803b03f613a4a0f8085211e22648448ee2838301a401d81c109c207ec33c81fd22ae1ee43df93fd104e08262538ef083fb3d248d787cd25960b3c3aa8d031dfd07ee71d82cb1c3907068a09516818f07ec03681b300d2031c7288ee31b4e04ca063c069010a13a470e82d900d213a465b803b0a9a01b406387b90f7e1f144008c5703e24a4c0f681c083f71534034803b03f63bc472f805b252507ee2a6803b0cf207ec84780c709c21efc41384a683f70b3c639412b9cea3a7c705812b1d5a059c74581f983ee44fa0b3cce919ca06cc099c4e9093e00d402d9517227e225c44c820903f207ec43587b128a612e49ed859b052a0a34114934c825739d402d85510cf204ac74591af05da1924753412b8136026633c91af05da01c2035c069013201ac095854704be0114a048105059e0bdc113813323aa3daa099d3a905f6487c0f28105008a47541388f4e82572cf403580691ed60264759914d1f2201a401d810b1efe0b7c06287bf104e34dc0998f2880d7026404d812b167a01a40358e95229a3d940b38f31275e1ee43df888d104e14542f695c10b323c2c0d585df0a9a55720b3c06b00d2026474a914d1eca026c08593af0f7e209c3dc888d007a361c037854d06e251542f68d37063a1d542cc8f0b0576059c431924480d7026c04c806b02574ea418d812b020a15a4997804504be151c03780bf0cf24f7c1188d50834f45347bc406b967a01aa07fcb9101f90296b35951680d7026403581a7014a02641ed81a680d7069c04c806b00d23a2c021809b0a9a07ac9de8e8100de49143cd8515021633ac33c82c311e60f748958807111a35b407f8366834f01a404c806b021607f418594b90f7e209c3dc888d007601bc8a68f491ba6373c2a6944d0bda51541b8812f0e120bec0d3430b83fa00ec0858f790a9a3cec0f590770586423c1858f1487531384a8b41fda29a3ab2035cb3d01320ea40fe806a86e315a434280ff200507f61ed80a585be01b403480830266010ca5c87bb112e1efc41388010f82203c3dc82df093e153469b951728da17b4a2a87e31a8e167c2cd84b10e7219d410c88a1046e1f9c148833f0b0d01ae034809902160ea428a809b00de15a433c806b05f61af40fe89130c32062c3688e8080d701a404c810b0752153428a8ceb013601bc33c88f300d622e44618d370bda17c474085990eaa059c95682bb10c501ae0348ceb0cf2026447985151b924b9c10c810b0586010c037880f0f320f741628e8107de1b4430c81fd099a19ac330853101ee01ac09c80a506e10f6e034810b1d3e570478a82c302650ea604c8b3d0136042c2b480690cf245349ef8ead1ba6373c7bc94b905be15343e087b90f7e51144078799111a209c2cc813305763c8c7b0839f85f614ca1b8c9130a6d0da60f390fb01a2302a1abc1e70ab60cd48bf4099967a026219ac7fd0ff61fc43e28fa684fb15440f885fa84d70b7c5fb426980ea459a0c5c0470c1902b6062937f0f721384a82409980d202647b58ef7015a01a497c8f7f0a8e45347c8818b044e319417b819d84d63ca20c5c1f121be1ff43fd90c1111a07c42ad8d370bda17ec79485990b6e145435440ad80d23bdc8a68f9100863acc16c80691d6645340348f91018e1efc41387b90f8a07c42ad90a901d201641808f7f056e402c2708d372b850266034818b033a19e461492f91dc63bacac38ecd1db20b448a68ef1013602b404c81d11d8102662a39421008a53fc28a8eeb25f23b8c76c82d1229a3bc468f80bd015a3b040d5836b1aca02642d4955320b2179c0a340ad8432010c1be8d370b4222e4056880f085d06760c592f900d206747ab81f104fa1f2c4008c2921be3d7a0cec18b185209a4034914d03164be40ce835684af0cc41a0419d84ae14541b483351e860c049e9800903390da60f8825706e2086418093f10f8e43044108d37058a0da478e437184ae0cd60f880430aa2437c3fe87fb100220243e2889b27e24a442b8940f066a002c62684b1046d09a6034914d03164be41ab92f90aa2151c1348c6505ee2ebc78a42698a2a095c286819d00b200241b68f15248a0dac14482691e764ff44a48807096230021b6c04306fa34dc2d0836c86af3de418081f127e21f2c4008c2921be3e12188c7fb05431f1413ec30127e109e60f881e1a8824fc20e0c21327e2002c25888151f6d062e034914d03163b6474a8f65007a07047ab830124761ee43e28278838301a415b83571d2a45347b281e1280e1ee43df87c5104e07041fd8f0a8383453469b8f6483171454034914d04fa39d4778821905b200eca0387c10f7e203c413818b023e0704760804703560a820e0d14d1de256fca03418b9cea0b648a68ef1280e1efc41387c1101e086428a82b706220bb40e0957103163b02188ce751dd6) (ReplayFast.packedGroup 6 0x1fc02e85650cf24f7c05e85472292031c04d8127843a049c3b186da824f159432a86170442178a03fc05d017a151c8a4809b0cf2017c03f80998d0e1d8c2b293df0db623cc32a8617117a1af4013801b038e03cc06c407f80ba02f433c809b04f2087202fc0d10386245202ec05d00be3a5c0358e49006203143dc87c500d23dac03f924b1db501fe02f805d00d2562a038c2df04320c047e1405d80be01ac03f8071013201a47328eb31efe0b7c85b87bf104e0a4c33c93490c3201747c8850902cd01760348eb31cca3dfc14993491bce37ac206805d09620b7c7fb90b680bb0a4c9a4861b006a0b7c85b87c1101e0864119870f0f7a21b43d8879921ae54749d0805d20c60f442cd883b20561e9409386772329026603f805f00d23acc113806b1cca01c47bf82df216e1efc41382930d320be49a48c730c323e443478755013212c42f94099806a0b7c85b87c1101e0a4c10c82332692186c1bc837f0f7a21b43d888571bd6379c86b93a10b3608a447286c5068d01c6034805f00fe3acc0358e651bd6379c04c8ef700e20bb46398f91093e103402d803504320b6485b87c10f721ef47e1880f0f1e1ec417d8309060e0504144811b06b9050616c8219006a4d24119823d02820f440b9879c80e301a47598ef7044e50343dc8fbf03823e4411380691bd21d940388f4e838301a47328ef705c60c3a04cc07f00be01a4759806b1cca31ac18c809905da558432d9612813301a48ab87bf104e15a418c8f6120a617b42cc809925ee3e4204cd1570f7e209c11382d9043220043dc888d1f7e1f04407803503820264946823b0112455c3df88270be21074877409980d217b42d08f290b36167c30c861b0ad20c647b0876b00d237ac6f39575013217c47a781e50eaa04d49f681ce8383455c3df88270bda167c01a93490c32186c25891570f7e209c40087bd10da1ec43dc888d0ad20c647b0876b00d237ac6f3808f274201642cd8fad03ca026203fd5190aca19e43278015242201fc0e0805f19de159433c829483835464118805f00d607042b28679240901fe18f807f261d070690882fb1ff2097c27081c11cc22494779425f865605e42b286790c9e00549ef8f9b27b24aa47cf8d53239108c602f82270aca19e4327921105f63fe4035951904620474a0687b90f8a09dc12f828905263984af2861919fa4a3213cc5650cf24f7c31786250d121b6c8a4425f85c6097a13bce5323ca3b9212fc2f90bc609dc56d423180be089c17185650c9e3034908806b20a608c427e866884630ad41a78349069a555c0fdcaeb15da103c5774177a23a032a0b3c543093902662f885fd041e1d540bb85bd0d1e22a417688a10eae089a02fc06b00d2017c04c8e4703f601ac02f80991c0601a472381671c8215942a6828d1c2a56d427092110c9e4c3c8c982fb181a01642db876b186a50120b3c16703f73fe472241678aca380c01e8d0f015a385204cc05f00d2026474a81671cda2ea47fc8e9282cf017c04c8069299d056602d80312525026604c81670062017c034867902b207ec7b2415980d23d5c095c03109d256da04cc05f00d2059c018809b02563b6402d8bcf1eca056404c8f30825700c4095416780be0824a8c854d0aca48447fc864f05f63b5c606816715c9082627495b08383343c042405f84be09e40e0805f00d6082415d85510aca08c215dc5651c2e193ca5c8c0d0f721dac44684fd232616dc2a685f8815b1544056425f8382017c2b292110c9e0bec606876b0a9a0b6412f90b70f72138444695ef23250a569ef9090851b153403d85650c9e51d460684df09c21dac2db938d0ad9097e01d821905b242dc847825f0f8107060e08279aa32017a12fc519234d070602f825f1ff20704327907b15c509c62df905884bf01ac02f85651bfa1544118d2110c9e0bec606876b261e13f402c9193280a16dc61a420980be031e2b2867927be026c8a9864f09fa031a05dd30f00fa02ea0e0ce7300b615442b2867922a6193c17d8c0d01ce059e3b587cb0f8a230444a85f92a2e16dc2709192818f0c5c9ec80bb9f3e283a02fc05f018e01ac0e0816701760822114d42d0f4a120c1f984248413017c03580c70382059c01d80690cf21534114829329720b7c3e087b90f7e20e43cc888d1002209c1048aad0bda17c421e82fb0e120d0488f9278845307ec7bc416780d200ec72894b90f7e209c3dd889702ce1ee444687c10f32203c3e182df196632dc33c854d2a2e45eca2a94450e121ce42cd84b104120bec10c8675058a08ec20b91b8841315a435f8ca70d0907f6176944883f70ca43e6412b8a9a19e42b483190d7e1dac19580690d3204aa0e0c6790ad20c6435f876b065600ec03486990a9a04ae06287b90f7e519c44688270bfe17e42f6832d119d017e063806b00d2382c095806b00d2382c74f8293006a33a467286990a9a0704756849f09d22b8ca0f861d0c36225c44a8899113e2024435888d0f622014a2990d70126166c005805d00be0b0c11980d507a21b74450884d124207cc1bd41c180d233ac2b480bf013619e42a187cd0c621d5420583c902d743cca8b412b80d219e42b483190d7e1dac01a8ce919ca15340958ead093e13a4a0f927d112e225430e861b10d62234a2985ff0bf2166c46788a901aa2282095c54d19d6026c33c91af0f9a))) (q (ReplayFast.packedGroup 6 0xabc153416b80ba0a7c1469461024e0474319816a84570f0c18f822a855f1bec09d83df1f0e4ec2153c1df165505ae9b691df03f23d8482f8c94827b01a40b3828d00ba5184093826502721d743b18755023a18a4319827f0cf20d9433586630df604f4345816b0ef61ad414a80c10db6101a0b5c78b0ba617340b586db28a105ae10181df159a2b0c2fb8ab0827b2b6c5778af9067e020609e8f7e803b04e4146805d00d2059c314863304fe007414f875d0cf222f48298099202e0f041e1819d0a5e477c09d808107bd007609c875d0ec60a3402e86290c6601a40b3827f06ca19ac33186fb0ca205ac41e813b20ba19e445e8099078200748ef416b8cf215d482980990f1614ac2e9936e827301a40b3805d28c2049c1468261023a18a4319827f0cf21824346851f0a464f7c3c2878d0eee1dcc829816b049219ac33185d30b9a19440fa813928a21bea09cc393071a078c1e58139039907d60ef81f4852b077c562401d81020072130cea7044e0984775428d879a0172093c05d28c20ba415581268503151c7e8427f813637a213ccea71f0a49cc78e4277854e3a2a0b7c16f1d3d0996132850d05aa3a9a132c2d305b63a7a12fc59304bd09868338e5884bf06442e3416780ba19e42b2864f002a097c0b3836f07762b3c4dd41678aca19e43278015181a4f7c31992110c5a1dec3be959902ce0abc13185c518b5097e33c805d0c6646f42b2864f2a32178c14f95e482e741240b942318ed21c7a114c1f103d63b2a110d2a921460f2a0fdcab915922a9c5608ac307a61be20fccabb156a104455e41f595761cf455e8acb082614320e5cab915962acc55d83cf0e160e1420b873b0f4103de2ba92bd039e02643a6846d01ed06260c481fa839316442c685dc81a7034c5d88bbd08262eca0e3c72d103906be09a86db0399067617f92170f0906260c4841528290626584841b162903de07b86be82e7305c18f86be82d72d740e58413083a2c220b3c78d0ee6485a093c36306b60c6408d407f8db60722035c3170eee3d8202fc05f185e318c637841518ed017e2408c67185d017602e8c2900d2017c03f8167024e3dfc02f807f00d201ac7328ef71ed60a4c11382d700b6156c2458434824f059c03f805f00d201742a382ef03ea049c0a0819d1f21059e03f822700be01a40b38f4f00ba37a40c495871efd059e03f822700d2017c7b5805d1bd2062416b8f7f0a8e10dc2b48ded0cf2179c2f290590132122c10e875502ce3ca41be845c82cf52cc13f8d1b0e2a03cc9fb86da824f017c03f80691e9e3bdc1138f6b05ae0fd402e854705de4e2c80b820303e2301a02fc05d185201742b2864f0cf200549ef81270aca19e4327801500be0eec4dd4127865605e405d40db85a2300203fc05d185205ac02e806b00d201fc72380db1db2049c7ab805b0aa244c4a8b941f09c23f147b2412781b63b6402d81f5184613a47b240db813606247ab8547086e15a47af867901b6561c79840db9b0e026c2f385e502e641647b290a5043a13a401b9323024e3c2a02fc05f01b6071a02fc0bd0a8e452403d805f02cd05ae02e8c2902d601fc0d7806900d6017433c81f90442397a0fcc06900d6387402e8e5903f2394416e8301037a38ec11486190da22f3471642299cb20b7418081bd1c7608640218679043a1d5411483ad0bd6138445c88b1116a203c3cc87c50fb60b149f883ef03ca346c3358e2d05120392114c5990b4209fc71641f99c3a151c1778fed271618640fa8e5f0da238b40a0820303e238ec72c82d7202e3fea0d7c16b00fe017403481f90452017433c81af044318c47e287cd098a13843aa85992682545a0d7c0690a9a00d402e85470cf206bc02d82310526097c9c587550441097e167821906024d42118cda71b4604cc7bc41af9de213a40d78ae2845301742a382ef27161d54034807f02d607d4110c54d0be222c441387c511364b14a0f8ef083f33bac6df8dbb0266481c7c2413383f204ca0b9c09b0a8e176c0b9416b82d6481c02e4173898a0994470416b80d201fc04d805d031201ac0b581731ca23964ac38e3a82e719e4034805d00fe026c0c4826102d605cc1498229044213a411842218cf201a402e807f01360624130816b02e60a4c11482210463561c7a4422185260882114cf8509d208865ee81afaa2e18640d7889682e73de4286854d1e76507c1fa889703d6108a0b5c06900fe026c02e818904c2151c21b856900d619e42f385e502e6394465c8e591cbe122c021905901323fb410e875502d61174144822f21f249f20b9c07f00ba151c21b85e50bce01a404d818904c215a40358679006a4f7c04c90591fda08743aa8173027a0a4c0b5c48b0ad217c445c88bb107220141a090df05f607940808fad01a2152a09ecf79027a05aa0b9c7551f0a13a498e83ad1e3a049e2cc827e81b702f42a391490bca179c2b2867927be41640934099a0a611d4202405f817a151c8a485e50bce2f4433c905926da087405e85472292017c33c8098818f01342a3812101b501fe0b9807f018e01740e3c0bd0a8e45242b286792422193c0b382810bc50706278942482e7017405e8547229201fc03d81678aca193c60684df0e962e6a0a0c04d03a253fa03fc5650cf24f7c02e80bd0a8e45242f285e7013601fc82c869080ff017405e809b04f2) (q (ReplayFast.packedGroup 6 0x1f0440782ab1eca0bb424b87672ac21e1430c8479089e0ddc95d42ab84e2153c8ab87b9111a4234014830f0ad605e41554329a2ae1efc40087c10f32203c018867305b208648ca92bf05f6429c0f282131fa6083c0449349205a08ca155c4e1284a16dc26d84970b7e19341fb42718ad600747b4856b003a455c3dd889702f20aac79380290ad600747c9830f155a545c7a684e12ac2314c1389424855715ac00e82d900523e4c6ef8de322ae1efc41388010f821e644078fd303ca0e7c85341cb86b615ac0bc834b0396014c1ae82e903e9072e1948e570396386c2a8968d112e1eec22241cb80520ca472f8e5700a601ec1bc8e630a9e0ba416d867301921f043dc879922c238e41558acf0c6618341c59029042e431c0e543798ad60072194c031065246f21b8c2e900d50d2e1a5802906ce3ab21a5c34b00520dc41bc83671cbd0de601491570f721f141b390d11de10dc6014856b06ce0dbe00e8f9286cf13f4920434b86b60d2c2a783672d1e38aa1b3c54f268e42321a5c56b06ce078c2b5801d22ae1efc40080291f123c9c7c9819b1fa6079448a90a706960b6c5c78b370bb2173ca12436ba0ce3bd21b3c01d1cc50d960cd90ef090242843de87b10f721f1401c805b15ca022c17d919e85cb582c172435d8052470475642e585ca553a1adc76723790bfe17f962c84c7309c5cf80d1160102c6037839904c602c21a6c1f119fe50020abc15700590d261709115019101ce03987c682e7225c4108172868f14e47e0413d999a04f219fc0291dc50cce244829106810cb60148eb4863f3b5c7b4829f860a157433982d5077a243c3e3829e850f570478c409d850e027218ec7cf27dd0a9e32684da84eb13fc03a8045017a58c409a8275054d0c6eaec836a854f5764153431980523a7a18bc72b09b90c3e5e88dd4861707ac7094307805239d217fd1bf2a7e3572165d16f18090aee8bc935518090abe30c86d0854f01149c0860c853f00047f54295a51e3d32146c25f167a3bd2143c78d08e61e0a13fcd371d0909e616a944484ef1ee427095b884d75094a5290a684cb196c84d4263838a43320b1c293269102de9c88163016d0626013818884c314047e5425f808a4cea0ddc2e9037505f633d867d02f909767b68f8d06fa3caa0a7c14f0c6a12d2127c63125ee142441f91c4832306444778eaa849b1574888424b806e13a48494249aaea44a44374241a6c6245211fc4fd284908aeaac953a83f7156c0f89333275d07e6177804f03eb0aac03541c997a237d20e3d1571cbd061e2df8d1c82e742f474a416b80523de20b3c4e109c656947c0413d86462c1a09ccf3f05363c6207bc03b04d5026602d82068103157410c8673061a0b5c8c24077807a5672035c63304b901a627e81c7044101761818b068043147c6b3401d803a059c034827f0cf215a49ef805d030e18a431980212092116403587630eba1e0437d849b219a0f9c1f0825b0d16072421b406b80ba059c034827f003a061ca30863308b219e42b4802120924f7c304849b219a0d4c63a92bd0aea57cc03587832b32400caa9812280d708942e685d3049a42fc09181e315922ae40fd816b154d008602e86330742059c034827f00421d8c33c801d0ad24f7c02e86290eba1bec3198459013223cc8e88187050e5184035877b01021a2c21b85e50b2a01dcaf984e103924ae48b88123054e09e2040c77b04ca048c57a406b82ce01a413f80210ec619e400e856927be0174314875d0df618cc22c88f30eaa47440c3946100d61a2c21b85e50b2a01dc09181df0e7a020203bc0bf04c601dc1ef406b80ba059c034801d030e5184319845904ca15a433c80210eba026434c812315f62bbc57e8aed15ee0f64a9984610e7e56ea010c05d0c660e8400e867911e60174319868d0a4618241ea856902ce01a413f93df030e51843c290530ad202fc0918021047e092c131843b1631008609185692b3207d4801801f0042189a00ec13900ba18cc1d0867900ba18cc00e806b01ee1164218877d02e6059c034827f027a1d8c314875d0df608ac3c0946103f108ae295813b2216073a0fcc11d0529072e5e895ce8373104c88f4191881a25320b5c70502d5062600c825e83030ccc40a416b833e3172093c7230cdd03de02e86330742007433c806b00ba1824319868d0a3e05cc034816704fe41249ef877f0a4e03dc14f823f0496098c2f18191030219742f040f780ba5184035811d00d2059c13f8633003a0f5430486790d1a148c28f82cf0cd6198c270865102d61b940c485990b52049c81f80f683130174319801d07aa19e4304868d0a3e05cca30811d20a641242918225221631d48668c952826072a0b5c1730cc6194433584e10ee64f7c82482cf0c521bec1c9816b0b32054c09380f7a21603da093c1b920fa049a0b5cc750e3d01ae00e805d0c660ba48ef806b00ba2b3c31982ab06ca0ba48de904d00a640a4ad795eb0c5201a40b3827f0eba1e0437d92b90b5217042ee413d878e08aa00ec01d0273474402e401d80ba2dfc00e412784ca3a9c73a82771d3d0076146805d28c2049c08e806902ce18a4319827f04c204e43b1875d003a099409e829f045605ac3bb826304924db40c481f9126a0904127843b192905ae093805d053e08ac1469461023a01a40b3862904fe05ac124c24910e2) (ReplayFast.packedGroup 6 0x17ea00ac015004902ee9d38e851d32150c67d95090c6259e405d817d0d1a1664755875504320df42f588b9101e4bac7e740bbacf2064200ac17b002a0de42a8815900b600a475a93a7260e3a1200ac0290ad605e407a80151cf2455c3de87db1a5a4e9c2788ec52486066c76e950929d6166411a8eee802b15ac01480f502f2159427884d70c9e057400a80ba82f705ec87381c30aa24cf488884e1163e1f1a0e1c0290ad603d41bc93a71d8905ee2a2856b02f600a40db8d9506f23c0c6e18f50836f0074768417b82f615ac01490c3003a2f34795417b8ad6430cb1f819b01ea016c95840f5803a3be2012c1c70ad605e40bd80250ad606dc08380911cbe03d407f823e81eb06dc083856b0122397c9cb82fb122a159c03d86731962153c34c80bd01ea0bbc2a38141201a03747158e4503aa070c10c8c1f080e0df496c82d70cfa20948c2937d104e279c2f883e10eaa1e120dbce1b0a9e19cc0e581e717961f1c3f88845002206da0e5ce1b061a19cc0e58e5703e2366488193c9218220843fd80130be2084c20982cc839738e42a3830d0ce62efc722821903e2366488190c110421fec2f885ed059a06e61098709037104de339886f05ae1e64a3f8812804b05ec0e3856b02f200940e5813681ff159c03d85c301fd072e08381cb03b30bbc2a3814901ba01340ee41cb8ad60244187810705d607a40e58547029207d433981d883eb439c79141d98a9e24540f2915f112a22c42b685ed09c21664667938483973d2403d8567272e2d541899271056a01a209bc56b02f2071c0bd80250a9e07640fa813700b6072c12692c30f8e004492641cb840e3d0209bc0290a9e34647788ecb1dd20bbc2a381cb270a04dcb15856d09c216fc2d485df0b2e08a40ca8c6d041e1d5486487fc83eb153c0fe805b055601340fa824d03ce4b0c3e3833504260a1410780112182067c42285ed0be243dc3388709082621920fac6991e5e0bbc0fa42ab80b60774155933d187613849208f0885574a1479741fd8a9e3b2c76b8ee922c222c42f8875523790766632802505d6153c0e5805b1b2a3bf42a3824d03b24b0a0e5cecb21ce3afa012c0250ad6024408381fd05de40340a082ab0a9e19cc0e58f8505823c8a0e5c219272e0bec17e81cb05ae24dc8c242fd8ff62004446889b01490aae0838149002e0bbc806830f1eca0a562b380f5056a12641b141fd820e04ee0ea945e804b15ac5e68025052a07f4177854700b619cc10c916d061a081c3e387cb1b723c6c4108801270a0b347e986e50dea04ec1f784ce852b00940fe80290ad634647788ee905de151c5e68ebf06fa066c9c2813b0bca16fc2cb859900ff55040574025804a074403f8ed71b2a3c2203fc69903f10096138856b22da1f2c40092851b020bbc2a38bcd004a4e1478486e50dea3f4c0f2807e83fb15ac34c8295044a07541758bcd0ece558424b8457204e534c9b981fc852b07542a7827122da1f1444a82eb005215b427082951b023d942a38297270a42b400b85bf0a5a136214ac1d5250909c69428ed683973e1478d891503ca3f4a0bdc56b02f205ec1b58e6282f715ac0bc81c7039600a41bc8de51dea016c1778547258a50c40f891f7270a1f1c3e586c70b061fc440088e91fa622ac79385bd028205ec14a41d980220cf20e5c1cb06f2398a0e5c1cb005215ac1b78107044a526417781490a8e013406e8f2704e2066c7c482d703b1072e08380290c72072a138c1e903aa0bf479341cb9ed252647b241c78ad605e40e581c71c1209c41558e730c2600a47568e091ce6153c27e805b0d3215aca36811b258a1a7ca4981f10f9616dc49888c124fe17fc35294ef12790aae74980291d5a0aac752835d112e0d2c44f437f85ae144c3d4841321c50d761558ea500523ab42a78ce30ada138426d94250ca619342db85bf0b86403c0ce876b0bf222fc463834ba182208440282d70a261ea417d90a70be20794a4e42ab80523ab42a782ab112a223424b8767065313f43c2852528490aae0148ead0a9e15b427084db284a125c3b3956105da19042db87850cb61dacb0985f905f6230c471834a84e3071c2b5801d1d61071e0e58271038e395c722940d0f821e641bc8e6305560e5c70d42ab80760de4731940d0f7222343e0879905c64bd42a780291cbe4dfc270826a838f09c40e582ab038e0ca41ae854f281a1f043cc880f00620dfc846435d8a9e056477443298a9e056476b41c7855609c40e5856b02f20d74194854f211a00a401881c70f821e644078f8506ff51541bac2e30062086495f841708260dd411943298a9e0ca21aec029061e153c0188f6522ae1ee44468c3709fa194ca1294550b6e170c8cb85f886530ca484642ab8ad60aac014856b22ae1ee43df888d104e00747c9854d211a1384a1285b70be209aca5385f90eaa0d4491c4271839615ac0bc82711c8a0d7470d836b1cc60dee01d8b61290d0dae0148e5f196242421aec03b0052397c1bc8e630a9e0bb4062937f0f82138447184970ece558426d86410cb6584c3c282fb0ed60d2e33986b284e300a40e5856b02f209c41a5854f22ae423408d87b909c21f141b5922105da346477884970ece06d493882a38f4e1e1423e82a306b90dae76b8af103690d7615a8220869709c42b582ab803a0daa138c0310052072c138869922ae))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc70995590d3e4ffa100c49f04020c9472e869f047d0806177854d093e0fd41ff866d0489076608381d880ef04cc06e80150ad6077c100837901c20a6c24f8e371c0201dc71f429b893e0a6c70384090a9a324a14dd3af0f723efc22195751cb909162b5801d0a9a151c1228e3f1c262eb46cc42458a8e15ac00e82c1048a0a6a160c5470a9a1a4c5d68755112e22fc2f8857111621f8c34e957685371a4c45896448403046c1018201156109de01e849f2b39093e2b5801d22ea383a122d3fd1c410376099824f002a15ac2a382451c2e09dc17b8c651c4e0a6c71a81d50242037213bc2450a1a04cc70b856b003a39541278015093e18fc0408e40848b04cc00a824509c215ac00e8e55049e151c0148e51194a127c0bc94250b7e4e1417a82f71c82143433995592ad61fec45885f10f320dfa122c1330ad600741228e54849f04cc2b5824f003a3952127c0150266381401e80c50f76225c3dc888d0ad600a47288123093e153ca33869f014a385a122d1750029082617b944683eb0bd412d41338266005427480370a9a507c44b886b09721864860854d0a8e127c12241e9a63a3c620e1cee71d9204dc769413382660054274856b0386545c00e88952ab23a8a0e1c209002905be014931d1e5504ce0998015006e13a42a6927d0c32151c177816b893e507c44b90c122122112099c379026600542b5817902de13a42b5816b11e242320b5d189275e159c03d8029039200dc27487bd10da12e430c8c3709fa194c32694250b8616fc0b5419185b208648eb940682df04cc00a918909d200a475a80370a9a15b493e88950c3213f4446866b04d60d3ca53416b8cd6403cb0f8bb908fe0672099c01509d202140b58d29002a39e40998e9900520d9c75a413399f204ca0b5c54f29760052076c2d72565036601a80331e1101463968316804b18c4a8484f10a86300c330872b0c9a470a00ac015004a393c06c805100520cbc72840d9802a009472780291ca24e9c0148e511c0a070c7134025804a00540b58015004a481c2a191db00522cec0b74025804a546406c402581b2009400a80ed1efa153c0c88f3921ce07ac78984fd284a16dc6b688bf118e43043f888050be20e8c109841318ca14320c8cf7d0a9e01ec27e8c37284a16dc0c881e50bf6231c4028fd31e2601340e8860d250a244a0c8c4fd284a16fc61b864d0ca63684853856b02f20c840abc46f08fa0672076c025002a3a740188f7d0a9e03642b58123018a09dc9bf40d986f2009400a856b1efa03640908ee100b607c48fb80990d3e1fec4988fd30a8e080ca598f1281b3009400a8ee10aa2056474e402582ae0092059c611005900be2a1867d238a14ea012c01521860de42b5811d0a864e9ca8491f90b3200949e78f191d7648847824025864639bc751916d061a19cc3e3893d279100560128015005e02ccb39802906f259e42a18e0b1cb2235431880ed05b6391c01d937f09c208e425e40b386f223540c880b281331f1404c40b38ad6007405940bb8052399a059c8d50052399c7058e1d0052150c31881f50f722254850940f1c5a1384929402f802a009405980d9004a005405d802e838f1eec3f8933f018902ee48f80b2805f009400a80b3038e59e49d3802f1c1e38fc9638e30805f01ec05f854f09e2136ca12924312262cb4016802f03d2380405d8e06838f15ac0bc8025002a02cc0e3824e85570b6429941c7838e02ca127d3a703c6159c5e884c70a8613c4a1285bf01f612f42e585c917ce2cfc5ea834717c506ee33982db07ea51fc61540b3a18602ca076d24323de03b40dd40b3816615ac00e8e210ad60074707950b18ad02ce86180b2847f0c946088e36813307c404c9102840f42b4ab0863b24c908060f8830a816715ac0bc9679016507f6a36889503eb1f14186920b074d07a62799509248257e42cc944e817704dc70140b3a74e15ac08d81e301662b1c49581e9017642820f4c69f1c2102ce9d3856b0236078c4958dfd0d3e2b1a04cd05127e100560128015016602640abc56b02f2055a0e3c56b02f213c4a1285bf0ace2f440e341cb8cb60c4c18a8351185a4ae41c441c78a8603ec242415789e2136c2b38bd1017e150c326950902fa470c20587cc81f7150c31d8156816702cc8618098816715ac0bc80992cf203ec2b5811b016639c427892cb2486078c7358e6d033659b2059c4f100b602cca1840998ad605e404c81c70ad602420e3c0fb2cf259cc75391cf25ee474474081e30b5a3a540cd837d073a2ce4080c5d5176903ee8ab80bb8f7e209c97b85990bea1d5412787cc803f19cc8ca92bf05f60fbc07d8101003e595204cc0bb013106463188fc505de131427082010d1d0266014920723a259e473a8e9501323a9a05dc56b0186046c2a791570f7e209c3dc87c50f821e64407908d0052473c97b91d12cf202ec2cc83650bea3b641ba8eea82af49942ed40bb805245b47604015804a00541bc80bb0321036627980d8817715ac0bc81c717a213c406c832f15a600bc05d40d989b601ec05f854500a20b9c08393f301b2244c0ab8914838f13c4a1285b722ae1eec44b87b9111a00c42a694550bf651b42fc81f3134a4e520e1d50b279d06461bc8025002a00a40c896731d690646b3f802482f715343dc87bb111a225c1d4826a814b1534052415d8a9a) (q (ReplayFast.packedGroup 6 0x5c04d88f1004a37d47b68eb5006a52e416f87bf211e18c441384e1097a47142534025802e01dc00a86c300520094038c3bf28d900960c18e948037005c03b8015005215ac756801b1eca00c400e8f930d86153c3198f730b160ef4181847709c220ccaca401b8ad60074014818f1f25005e00d8071002e0094a218077002a15ac00e8e1b1c120a7c73140258136005c2b58071003a009403b80151c3638247318e450d8603da038c0930037430c03b8017002a15ac00e8e630d86153ca3681ad091e0c0c3398897113a1c2413387f1104220e44718013002254ac2b782cd251e1dbc952401780e213c42a1809b065e18c4a848017003616b42d38051264e12b2052c6c3216a3012038c0a500e201dc00a80bb091e1d5417a860881770bd42b5801d0d86182431994470eaa0a047c4866d05a6122c2a685f111621f8c4fa878113d9029603b8015012615ac00e80a506560474361813c814b0cac6668ef51d62016c91f9404812715ac00e8077002a0cac0da407180ee0054049807100ee02ec2b5801d014a005205dc077002a02ec1498035065615ac00e8ccd0a8e3bd42a8805b280a0b4410c84350f8e202441082370466465416286190cda103c34882f71f1102ee03b818f002901c62b5801d00e20c7c7494071831e3bd475880712971024e04d809300f62f4405f8077002a0cac2b5801d0a9a30dc27e86412b46244ca1285bf0176033c1658f68819f13f4149854d05a251b444e8895107222341a182fb04d502ee2a3856b003a1b0c7b49385006a0a4c168821905ee033c7c4802d2b0e04947a681351e4e0df44e596230465024e03b856b003a038400a80bb0d863ac47b48093297102ee2b58077003a0054a3980bb24aa3a4a05dd4b903063ac2052ced705763da2049c0770ad6005419587b90f76223444b80931dea048c052409380ee301400a40778ad6007404980dd017601dc06e8029012615ac00e88d501fe151c17b8c65175e38b207fc093005203741158e0a80ef04ac03b40dd82d6046c07f80930ad600746328e3105ee037471085510a8e2eba0b5c07701fe15ac00e809301ba38842a8816b2bbe31320b5c16b0ad603745e6811a81bb15ac00e809301fe05bc206811b0a8e069422f8e4b1c7e0754a2f810701ba0b446328e3105ee577c98e8b8b171e13846c941a581fe024c2b5801d023605bc6328e310252577c971416f81fe024c2b5801d023633242a3809b093e05bcaef8e31263a1384a1284db0b7e19342a685ed0da222c430c87e3180619b437d8763043905be08d816b00f601340a0860d05ea244c61b416b8ad6007404980ff1c7e03fc2b5801d01263974ac380768267122c1a2946c81ff04ac08d80dd00ee03fc63282eb0a9e151c049849f175e08fc70840ff8ace01ec083945f03aa03fcab3411b8ad6007404981331c1e046c1958123275e1ee43df87bb0f8a2234400889702d6084ca3680a5066e4fc4710416b82360cac2b5801d012604cc09181e5122a07c47104133823604ae36180d58a9e55fc2b8409383fa04cc09584e90ad600740498c6502de024c17b85470a9e1b0c125861902d5024e01484e90ad600740fd8f8d02de024c7b6928503a2561c7a840938ad600740148f8d091637cc6f782dd11e20864274829317b6186c30e8037093e15b444b889d1132202443580d510721ec411994530682435c04983d10b360692095c133005207f409584e90ad600740e58eb483fb093c14a81fd025604cc19584e90ad60074090827d28be31940ea829b1746483499e8f02852b093c0fe856b02660cac090801d025609f480684e9052a0a6c5d1920d25da3c3a14dc56b003a4c747624295826615ac1958121003a04ac13e854709d204fc8088323052a0c0427e8b02852b15ac00e8eef2b0e116a13ec4e91a1239e2127c1330a9a0cac2749517112a22345e8809b0ad6007461b84fd04d6194c3269425064216fc0ab41fd826607ee27481cb893e52fa0dac1231f3904ae0958132823701dc06e8133002a15ac0bc849f0ad6007408d8e0f0a9a07f42a68c8705da125c3b395610c32093c270942509b6170c32d81b50652584c0e588bf1bfe21ac8b5411b8ad607ec270827d023606d617684970ece49c40da9219054509f60fd84e1284a16dc01e82ed0ad600749d787b90f7e2234413822b0a9a51540bd94a71ada34dc3aa80f31c7e38c4636962c848b223497741fb807a4552040c1f11a1651b203bc3790ad605e400a813301ba01dc0fd824505de151c0a0854d01022ebc23540818a9a151c177827d09c202045d78e288103127c9208baf1c220204712427da63a545c708809911290916083802905de05040a48017048a399c7168277aab23642122cbd1052907ee1bc81fa840305ec9d741fb8266005424f820103f6381c70c8e5d11ae32ea0fdc0150266127c0fd8e0f1bfa08fe33993c91b3107ee2a680290266005401e93af28ce1ee43e2888d04ee388436381ed03e207ec13e88e501d211a436942018266005424f82011c0e3974b1793ae8403038401480dd0266005424f82010812382c33982b32ab255ac3aa87fb0f320dfc8de8e02840303740998015007a4ebc3dc87bb111a225c10080bb0a9a05eca2a80a506a21d54194420184ee00520fecdfd0d3e07f203bc0770266037400a856b003a076424f854d0402) (ReplayFast.packedGroup 6 0x145402085a11a6e06b445c88b1116a22ec4078fbf0fb620148ff83311da2017414b8baf1dba3bbc16780e480cb007c00b856b003a01dc00a8eb1051a3e4a031c01f002e15ac00e80151cf24be47734025803e005c2b5801d00ee005477a810b1ef9007e00f80250d8601c202ec0f90029009600f822b002a1454012810b003e005c03b80831b36367c0148f79284a16dc02e803b007210b41cd8f1280bb007c014854f002a020ca3380c526fe51543dc87bf09d62234122882710fe17e425284a30bda1db438488a0804b007c1158015003e030c2b5805d023e0094130854f002e01dc7708ed70d862fca02ec01f0456005415b801f0a9e005c03b80831a2e344c33980291de2018cb1895531dae3ed475f861904320b649bf80c528ce4d2403c84eb0f821ee43df8ee9110e203c3cc9223104e0bb424b9035055602a44f64025803e00a406180170ad6007477186c300b9007e03286c301aa0054012808104f6007c12f856b003a4be419180650d8601dc666811a8103019436180d500ca1b0c00a8025003e097c00b807702663ba2032c015003e009412f807525f214542a780170ad600740329559116234dc75d8c652bb20c6c0e1850c803f005401285470a2a007c049940921c20b3c1448080812700a4361854f002e15c444e883901323b0463280928133153c3618571112e430403b8017005234dc778401f802a009497c85470a2a005c04d80dd019e4034167809928fa438412982b9054a029478a8f051a7644cc90d8829003d029600a802525f2005c06e900d0a8e0114a70850d013214548708289019e0b3c3398277002e01dc00a81a704164cdc1be803f0432068a04cc015004a4be4022801701ba53842868547201a15ac2a7801d00ca3b8c0e194b32d2a3aea040c3030149009600a85150a9e020419586c3004a01d404c84db0c820b2a04cc56b002a005c03b8e73023e15c43cd8897108e39aa012c56b002a0204195802901323a041d580248133020401480771d5a35a46024081802a145404d808100ea014404c856709b6509432685bf0b8602b407bd0ed01b7036c0ab90a681b7026c23f8471033902b600a80810132042c03b8e9d093e39f45dd8d368133005428a801700ee39cc73782b72c6239ac157866a81030054040810b0631024ea958eea8103005c1834065802e01dc00a8ee125f239ca031c0630029005e00a8b7f002d018e024856b003a0aa41b8401783e203840148081012601942b580c3023e018c04c93af0f7e20043dc87c503c2005a04cc56b003a00547c08269050d018e0318065823a005403a84ff00a202b42a3809b00ca0bdc3b393850f4e061a032c09900ca03dc08e801500ea02b404080290aa215ac00e812b2c6209d41448139027a03fc99e93fd189a12c440380da827b15ac00e808100ca04740568015025609d409c9631051207c424582dd21be200c41c941082733d8c1ab8f348257026403280f7010215ac00e812b1e4103de2a880f6825707c4032831121bd01960568099012602042b5801d002a01942868c6504f604e2032c093010215ac00e8017015a047400a80991eb61b1c47481f11b66001c2a882d702563c6413a8f3f037a1e8c1fa8335061218dc10983d700c904ae2d0836d001247aa08ec0ad0132024c04080290aa215ac00e8f8103e20c0407487c70f9643044008d3721be3cac6328f8c815b0264049808100521544070856b003a0054751811f1d6a09a407b8e848133024c04080290aa203842b5801d00ee00540418f7d1d623da40f8809909d621f4666908704320b449f887c70f9620844609195058a17fc33b84650ee1026604080770ad600740498f7d03e200540229517267a04aa049c081002e0cac04980990d8e23a44558551275e1ee43e281ed111a00a40f88c5702ba166c2de40998126018e2b5801d0102001c014855100ee00540418de31f263da401d80c528aa07c405692930f721efc3aa851f0a5a018c3e288010d1a4fc4109861903024d22049c01525f202042b5801d00ee0cb475884ff056e19acb1886190125020600a80170a2a07c434f8099001a1fec45885ed041e0954a494017823a005c04040ff8ad6007400a8f8d1e423d1c27f831a810303fc040813d005215442b5801d002a3e04751807509fe30442b880451e7e225c14b90c1063634dc78c413d8ad6007403b8f7d0ad6007403b80151d6251b4608804503e204ae44f8f4d100a0a5c86f8f88823b15440f8892f28d9046e1148203182503fe2a880ff023600f4a33411b810203fc00a92f90ad60074196946d112e430415b963104fd03fe00a92f90ad6007403b80811d622fe47b44017802e51b207bc5a11899037600a8105067d033e00a9409067d02ee03b80151eca2cf47b440938da23a1202ec11f0646017203bd14d0029009674f81731809006e0a7862b0ec21002002c0c9000a243a00bc89503e20a82002c00523ad0056014801b002e01dc72f92070ad6007400d80171cce01dc72f88d5002a382c0128e47248613842d840258036005c70580770ad6007473392150029006e03b8029002e15ac00e80250036481c7c94025804a006c03b8015002e18cc17a86c30a9e00a42b8889d1072481ca9594471f09009600d801700ee005490386c30052060c7b2401b8036474400d85430ad6007403b80150052))) (q (ReplayFast.packedGroup 6 0x21049d781a480e701cc01e82e702b101ce0398159007209f47158e2d09de0dec712427d80e64b24b308e5e80e714fc03941599fd20a940ab80391c624b24731803d0ab6031494987b900ce399c2af84f72a0900e601c815909ee157ca1c90a08183030413e40f989f603e20acc30902b10b9e17380c4851b468c2834159854a570401c85a51f26315c146815886170c2cb0e43138f8a4c22185d4d12c4100e685087b90f8a00e40bbc301261100e60bb8039054a0c240ab815d035a4824939861907490c2685082e78f7209fe3e2830a82ef508c8504039a3a209fc01c817705cd09fe01c82a502ae05de285804b234612fa01cc2a50072016c1898315033609fc04981ad052605da13fc313062a09fc02d8308862b490c27094348627520402d82a521a20c460cd854324521384921809303ae0c3eb3c81f286170c349844309a9023faa183c2a502b90bfe29f93870c66477217ec19528b50bae1528e5c85cf5244052415583d2024406d40f58216055c04880f48167114c227909f02c2055405942e3a89a004491142df85ee025a165cd6f029d015602a804d00f10b1604a88212642052a160c2d500621564918923b0026484a15dc63312510ae62ad8636855f36540b942ad8ab6499c8bd42ab8f9e45ea11ac5f107ae1c2440f407380ce155c25081f1252201cc83441f7824e07dcaaf415b826a014c0e9838f1aba4a84130815b0baa08d2151c4e50aae00dc8a88e5b18861f2430c828910f20a8c332427585d209d2152c01d04ab0a942878254854b180c00e42a38c821602150c5411ac10a6e0f386c082ef0b7c0bb823c85331d3c12c8406852b0bbc9c442438486101a0acc55b02b2399a146c5990a0d0a1e2af950482db05b4b2e94de815702ac74f428192a6068a12bc48b05c20d2406487c10f7e20e4400825684ff4884054427d8db6305213ac5e50bce51bc9b6426b83aa07ca133cfbd01d102c622080b084c3074c17f414783a2051a06cc03701b109765b9801c84ab158400e40e5808203920a3c0c1028d08d62918576840f150c10341d785c650343e087bd101e1f6c11a8b1303ae00ec9a5424f89160b741a0424b86462b42122cb531696104c5a4423f8a0a18c438341178a0a0adc08b96352a4d08de7f38396802b00548214229802a139a113c0150531088600a90fe843b00548d4420f802a266a105c0152c29080600a86aa83fb005465e41fb802a33020f9c015044d07be00a8cee83db005467641e9802a3ada0f0c01519e1076e00a8df8839700546fb41c9802a38320e1c0151d1906f600a8dfa836f005469341b5802a3dea0d6c0151f05069e00a8dac834b005473041a3802a3e420c7c0151de5062600a8f24830f00546ee4183802a35320c0c0151e5905ee00a8e2e82e70054741416f802a353a0b5c0151a91059e00a8f1682bb00547ca4157802a39a20a7c0151e9504f600a8f00827300547674133802a3d4a095c0151e65049e00a8e3c823b00547a7411b802a3cf207fc0151f2d03de00a8f2881eb005473240dd802a3daa06dc0151d65035600a8f7e819f00546f640bb802a394a056c0151ecd02a600a8f58814b0054724409b802a3c3204cc0151d2d024e00a8f6e810300546c74079802a3aba03bc0151d4101c600a8cf280cb00547614063802a3bea02ec0151db500a600a8d22804b005470f401f802a39da00bcee5002b009400b80150a2a50942df806f00ba491426d864d003e15ac00e80290392026c15288d10ace036c1104025802a005c037805d248a0a241cd81ab008e009403193af0f76225c3df88270f82203c032803d005214542b580bf003e00747b682df0bda545c2cc84b10bbe08dc0c481da80bb009403193af0f7e209c40087b9111a1f0441c87c300ca00f4036849f002a145400b801f0ad600740418071284a16dc03b82fb0a9a515469b85ed0bf6224c2fc87550e12166c0f781f30e72049c19487e51222120402e875b042a3c3c1708333034101de0388017004a08040314071804a018c9d787bf104e007c2b5801d005234dc7954065804a018c01e806d093e00a400a8515002e042c00f856b003a3e049d794250f721efc3e185b70a9a2234413946728aa17ec2fc85ed11261c240f9859b024e107a031c01f0ad6007400b80250052072400a85150216026c03b8f7d1f26159ca12854d0b86018c793839b21da02ec01d94b928aa1ee40bd8755111a11bc1944063803e01dc2b5801d004a00a47c98017002a1454a1285b70a9a042c7be80830072428458694550f721efc275888d100221f42fc82ad29b1005e01280c3003e005c2b5801d00ee005477a803d2116031407a87bf104e34dc7629631258209a2012c01f013615ac00e80150a2a018c01481c9004a097c2b384db284a19342df85c300ca03dc7424065803e15ac00e801500c600942a68515284a170c2df85b709b6193401481c900ca026c69b86d111621864446826b0bf21dac0ce846f099900960128029002a018c0858515003e15ac00e8eb5008a151c9eb8105281251f4a7080b1070209747c6848b1615009600a80630216007c2b5801d004a3a8c082947d02ce07a2031c0150a2a007c00b856b003a39e4031802901ea01d40388ec518ca0c6c7779587036d01c600f80170ad6007400a8063005203d42a680751cf2151c02280771dea) (q (ReplayFast.packedGroup 6 0x7c41568059267202ac7024067893e15749449400800f0034000800700ce021c7074067800207c400380e71d46003407080831b2a4b1408c8e850f960c8c180880115a2437c10181591d55001e00080e71d460c040708323001a001c08c86031609001e000855b03e2039c751830126121f2c46085fb0b6e200486f8eab1d320b443e38821232a19b428d90c10432001c006853f213a30c47588eb5008634dc0338e850f22011c0d58ca1024a1134346400780023a643188eb10086127c30c80e7000233e40038ea306020b4410c80eb097645ac2cf859b0ab607c498491850f8e1f2c33b8675101220043d293450476437c41d8291070503ae180831310d1039e00082a501ce03ac70780ed1d62003428781f10546598475a40ed81ce0004152800d25923a146ca8e0f1922045a073c0e700b7016ca1885b7001a180c28781930bc1039e0f880e681d72c6c00640e7807200340008b1b00b2382a01cd661001b000401c81710aba00340e482af258a473c3e7812d00f100360b8855d001a4a240f881710aba4a5a006c0010072127c03c84a101b6142c00692b1292647ac0ca85b70b3213d413295fc81af26b4108898e8073035c073803902e21574075813d02ee05ec1268b970f8e00442a382ef175903ae06b81f101ce00e40b8855d061a19cc07682bf01f241fc3fa87cb01d6003414d40f984ee053a076c0d703e2039c0768d95040103b60b8830d0aba099a06bc0e702ee035c097920701f1035e0bb80e701ae07cc01c817102de05ac0f880ed03122b4c04d4177a5f200e207cc1891b2a069206bc03901ae039c07c816b82e219cc09782ad02f504be13b817081f300e45e2832b0312365407c40e78072319417792f903e605040b5805b02e21574186823700b605c42ae830d0ce6039c3e387f10eca04bc095416b82e21574093822103ce0c340fb8009050904be42082ad029d00e60b5817100723194097416b807205c4070821d18ca07cc0b5811b002a0ae400493d282d705c401c81d102824a141679181015100e60b58177015207c401c81f301da05c20bbc16b02ce365405d81f102e215740708517043a06d433982ab01d105ae0b88039025f0d340f9412d8ce645ea071c2d1015900e6070803903aa09ec0bb403982e20734182855d054a03840f882031a7a1f1c3e590c10fe22084460820502d6060c09e93d30bf6003c004812f025a1e8c07183d7090e00e43f281a10106048412540399a7a1f243e383050aba229c42185bd0c8a19cc93d8039067609ca102c1f1039a05c483f8d951a6e08040a78517217a04aa0e6c1671b2a02ec02282970236059c0b880e1043a46aa0bbc12128bd05c6152800103d205c4099817718ca09ec0e6417783e60a940f88205035a437c3fd87c502ed08161528171026600040f482ef25f205040e6c1571b2a06020b8c2a5000207a40e68171093e0a940e6855b000207a42a38c6503e60d5c0d682ef25f2055c19e9110839b0a940c0812921023efc45881cd1a6e05720e6c2a5030204a48408fbf116200040f481cd172e055a0e6d163231d05c68ec830682d300cc06640f9834a035c0da40cd8336432c4e540518066066c02840c989ca12e2039c341051201aa028c821012a02bc0a582c5024a003c16683ef082a09ac0e64039861a19cc8cd9316800b3a1c83f8e7a800301cc0648039054a00040c080512cb2032401c82a50002060400291b302b9001601e82a50192000496980fe80030324000800506f601d611580ac800b46cc00080c900720dec04d4001800a032406180e100ea13fc955819505ce0004958400581f203342ae80c9007203dc08e81ab061a19cc6ae820b000903e6064803901f24c5c3e385170f764ebc0c440f98356033402882a90aba03241868673262e00143e382cf05b61eec0f993af071e35749408447029d03363398b5a81932c6c0284059861a0c7490d4051819200f4066805100b205c4152803901f23c6202cc051019a032401c8059046a03e63768f0480b3016402882a5007259847954059844e014606682a501860384028811f04d21e6c02c80f901ba03fc06a8bf1297103e602880c9019a0a9478881ad0dda02a2028c0cd01920144a6382a5018603e416194070f721f14376820481f33db414f8f5680a314fc28881ab019a030c03a8051292a0a3461889130b7e062c8ce864d11a2172459780f905f2077caab816881f303e493286fb0ec21a3207cc3910461033606680752bb2033407c822781920a9401c8226819b03241528039019a021c113c18113ca059a043c6330562021a066c0c9019a279416a8226819b0334064850d04fa0b6c113427d8a1a3404064423593ca0322113d4070f721f141528b67040b4c241808f80819303241528039040a06040c48c5705ce16648f78226840b081406491b301c2030c08f82690501081607080c90186047c2ad803902ce06d40f8843f2bee02a402c820481930a940418039019207c413e92c91efa315c173827f00021fec4589493256208d410940c985aa01cc14382a50072315c06485990f72141c13f8f26850f0a7c9648511054a0b540f880c920d21ee41438f92851b58c432d949484fb00e41468f1284c314b429a814282b747b41ac956282b30984295815a80e73fa40398159061a00e40bd81f1261223243e380a50f76) (ReplayFast.packedGroup 6 0x4012401f8002007a00bc001002d049600e8046810b02b490a815c808f0494042812f007a011c03c80e903d1011e0978085024a016401e82d1043201bc01d9215297205743e087b90f7e203c7df8827025a04cc69b8181008e06ac922828904660ddc0a5412d810a049402c812f007a485410c815d29721efc413803b0f82203c168806f025a062c0d5924525d250aa01ec059021606d403b81ad007a0b64900412f80b2042c0928085025e06d403b822b035904be092808500ea07cc09781370262055a0acd1e9164d055e092808500f20264950814d84ee05ca09bc12f010a049403a81f3026e02640e18049024a021403c86730ab209dc8bd81730ff20e3c0d5814ba6ce4a3a09bc12f026319cc16a8b270f821ee43cc81971fbd04be042812500b2042c0ae809303d22c9c3df88271a6e0eac0c0412d9a6e060203ac059010601bc1698075037a076c0ae809303d2122c593803d0f721efc7df8801104e55d409994451a6e085486f859f030206540ba81e5031604d4817821f238e123436a407580ea156419c814f0456070a03ac30305a601640378075009204b403c851504ad04b62ac83030ce60164037849f04ee55648c287b9042e2c9c0c5817280eb01d404c412580b2042c08e801d024a0b7c0f9812d0152024c12f88f1067209dc0958361013504b602c810b003a04b40d6812505be07cc12f88f1026e09dc08d836102cd04b602280590216049404b81050a8e478405882df03e6007408e812d091651f428a818107020df42d08c68825b016409290bd105219cc00e825f11e245ea093d47d00b10496042801d023a047e0ae80ad00b2097c0d185550942042c5b181b4823b4f5c02c40f382fe0a741c3825a81cb016408581bd034e01c490a8080816b01bc085847b01e643ac05a40858096142c25f40598002021400b801d00c604740f9848b00b2007c170821d242a01741de883306820a24aaa4059800201648a6818e80b3000400e80850646005c0318303023a07cc022848b00b206ac0728d6f027103960e88135250a2e7c0b283e124c1016600084af023a07cc042801705a60194043804100b2208c3ed880b10da12ec30c955305120ac4072805c80b300040428017003a018c1818673217a0b1c02c805c823b000400e8063010a45340c7811d18ca09dc032411d80020074191801700c60c0c339801f023e0b540c88ae905e60172042d14d056e58dc00092f9003e063c04284e1056e007408e80651ee258c4b1a411d80024be400f818f2ba2000408e805d25f20b6400f411d8002063c00082a925f2007c3198130822f55640c040fb807a010c04c4003818a000c01d928f025503e600e810b014a0184048930502ba0c440f440ed8266024408e402b983200ac13140eb81ee0074048818081cf31940ec40a581ce03ac052817a8177166c2cf87a4814b000400e81570ab2069424f80250ce614743fa80ed0392151c63281f32aea049ca598141020e0bd405d8b63014903b600e81570ab2069424f8673112620a4aac87b901da2bcc05d40ed8002069401e849f003a055cace81f30ab219cc28e88c1004a1d9c24b832901e903ae07381a5003a09dc0ab40e98ab22dea073c0e7000200740ab8559004a59cc0e480e9024e06ec18740e9a39e03a40738001003a009407a8001003a055c3399207039215640129397122a13c40e082fb03ca490c2db80a50bf6086416c95f5117d039e05d920701ce0722074c17b240e03a40e480bb01cf007407340e98002150c00e81fb004a07f408380f50392159c27881c10b7e4f3c07d8d5881cf055c90a91d10149038607080e6801b00cc00640e7800204e412981270066066c0a587db116a34dc903814e81c317b44588fbf23fe004400e83a7026502ae0d281890fde053a043c00100ca16840c7406787820f140ad405b836250ec1d9956280b3085c17a804f0c6644e201cc49f056500360cd814a800300042ae81f1007203a43e588c10bfe1dac40087c7218201640064039861a00060338039054a0034000805b0226395202cc5f104261d5424086030f1100e60f88059010e02ac149803909ca00dc86a906f1cb61f1c219860510d6236425b888f0b3e1882043c00d010e4b2402c82a5000207c496287cb1002437c6328f88815700e402c803709ca51a2043c03900b20cac1528001001a03840f88d950c06021c1018f0315b205341b482bd0646303a043c0591b2a0a940f892c50f96200486f8f210f921ec401c800d000215045df8f0f15563f8c1528d951e4d00e602c82a5000200e40f88d95258a3cac3e58c651002437c7c64059854a0034000854100b2021cb0b8e66810f016448287cb118220042ab800d0c0607c42ff90df0ed60bac3b3878280fb0a4c12740698a1e180c6b1962123be4d5c17b835323d9001e301800680cf0034890800080b30004089800c80370ed41e0807d00d100061528000800f143c17f40058c660c2a000c00701ce0164000800d000a3a749648e7d1b2a45347024005800e0384073832300ce01642ae800128020d340f887c70f961fc441088c10bfe1dac04390bd001a4b240f8800119b23a4473d8cd5000a365400d8e02810f42f4749406780b2039c000830d001a038488d8e9d069a3a9417986030ece2c143d38d77023101660738067093e157400680010ce6)))) (q (q (ReplayFast.packedGroup 6 0x34dc1b686191172003ca9e95528083512c02c403b85b20b7403b40098026002401d827700c900ee004803b0026010413b86992ab220c4028809b0dee2efc027816703e60bd4245830305a601ca028c673093e156428e88c116c6059c04881072b0a03da020c013001209dc0204047813e4a62020c69902e64ebc08b87b8801301440098009003a0102022cff722ad010607f930500c603d40d680a500de0494ae081e9008a4f5c082940923c20b7c04980b103e64c74245837d09c202dc58540098026168400e80630012029412f93cf03d100262d08041033617b436888b5117618643d887db0f860034057915700120ddc0f4808b051208bc0fa80928077004c01d804700a300740c04047828a0074099403b802600ec09e85a1008e4f3c0e1404781c204f201dc699002600ec0528059008e166412985ed03d622ec9de87c3275e05ca01dc0550fde004c01d849f00a2019202ac0130076127c2d0808700a303dc33984fd284a15642db9250807700dc24f806109ca155480d8065030602440b3867324620c0c90d8dc516c60ce43f181730f6e20a443b809b03e621a40279285011a023c31993b31aaa12dc0cf819905120a3c65685850c86167c10b83f90599004e0098599003202b401d807900a2047402a8bed177e02aa02ac03b0a8e01e2016c02d0b1e2fa2028c019015a00ec03c818f00a218e40da4051803202b400e803b00f207cc009859905ea01540d2804f02ba061c591832b091608a42a3928504c619cc0359385051216a42c6834103120774028883280ab4f5c0c7403b803202b406682d505b606d41ad81f28033089401d81b5003201e400e8084803301540c48019007606d401f801d044a01fc08f81a480ff057485e882310160b4414993450c32082202ac01918ca00ec0da82d101c500ee0c780190026166401d818919a22c3c03c403b8032004c01d807905b208e201dc18f02160694083813a8033004c2cc818f03e600640da810b034a00ec1be819b00fd00ee00c81b5031e062401d807900aa4dea01dc1f30026166457f401983e60064ac3814e803300ec00c818903a2063c0f9801d0a8e05748f081a5019742f4181807d9ffa20c403e403b83e60b74009859900f200eca27401983e60b7400985990196065400c80e380f2033611c80128033063c2cc8019225a0692065c1f3003206941be803f015e1f7c3ee87db0f321efc3ff818f05ba122c065820d00f2079490f90bd02b900661be803f05ba0a4c0cd8095015e08cc3ee800b0f66022a009c125034a05240c480330336038c0f98019036a08a400980ad05260df404a82330016003c04587d926b902560cd880d101e1f743da935d001208f2009c01300f207cc1148125034a066c0da848b0066013c00e82f504c6057433982150ffa1ffc04a88210f620b1c005800f042e033200cc0e303e6004c03c80190366004c03c82ef002601e400c8103029206240718125034a066c0d888cb02d207cc112837d03722d1c108839507c209120dcd60f07d60fa41b141b183e606240c78f45166e02b4a5095fe81c704940d281490312004c03c80e3036a006409dd0e70276053a071c125034a05240c4819b002601e40c7832b01c606e40a781d5039e0bdc59b85cf0bb22e34a128b890346132400e8b9302ba0c0c5c093150506445c0d841cf8292062400980790372053c0ea812501c60694195819b171e2cfc56282f1162e2dd405641b9824a439c0d240e3834a038c02790e7052e053a0a4c149037206d40098079003a057463282cb03e506e6009805500f2074488081352cba151c63294ff250a09846e0815f0d190526009805500f200640a441b385ae05a680680ac8207063c8a78915034602440ae4019831e041c03c8013860e004c0da812505820692009c125034a00c41838019029e004c056867305b2032c17187b8803304940d28307002602b40c78091034601ec2b381b3006219cc16c821901961ee43df8ffd2aca200441382c705f6040c0f29445037217c2009c257036a04940d2825b03e60b6c85b87bd0fb61ec43dc8fbf0f821e640c7801d02ba02440d1807b0ace19cc1748187164655d40a782750026079408182fb058e0b24005800f042e0fbc0e78019026a05a40c44013803a05742ac82db216e1ee444687c10f3219cc018959d0026548c4fc425b84ae0d6c0da425785aa04940d290b70f8220e400e825b010a098c12b834084c70074181815c84b704940d28293015a00740ae90b70f821e6401883cd03e63f7c009959c84af18cc245845903e500060008270849b000422d424b800238820dbc001036d08de0008e16846b0004686418f8002063a118c0011a29089e0008eba8443000475e420b80023be2102c0011ddd080e0008eca8403000476841fd80023b220fdc0011c2504e6000813883ef000476341f1800239d20f3c0011da5076e0008e1883b3000464641cd80023b5a0e4c0011da906ee0008e148343000475c4197800239e20c9c0011bf906460008e6e83170004739417f80023afa0bdc0011d890196000806482ef000477340638002018a0bac0011dd505c60008ee882df000477a416b8002386a0b2c0011dc1056e0008ee282af0004778414b8002384202ec00100b904de0008e6c8263000476e412f80023b62096c0011a5900a60008028804b) (q (ReplayFast.packedGroup 6 0x1fbc100402580024034098800706fa0094b438176804b00048068131005a092c149800706fa00cc00b8027101e1ed4a88953902de3f8c10540078002005c00f817b18ca001a00fc0010542005e00e8062800f00042a380071ac205ea003c5471ac2013400381150002151c0bb82052b0e0934100803d01bd001e0008547000e52cc890933102ee0804ac38204800f0004998817a8003005c8908017008e0124003802500020684982804280030124014801f0002011c1498037217a0b44411880b2c8e4d1200fc0010052012400f8007004a1a64191802b0392088414982d103360c0c5748c19162e2d12015c69906460c0c169848b184e2f648878c19168a0a4c0cd81a0804b014401482d30606005c0008049003e01347dc8c650282001c34c8323091600ac149802480a3000402680171f72319400386990646007c023849f009200a40e482930ce60c0c1688219005646142aa848b2cc205d2024c0290002007c00b8541017a0124632814103f6076c34c832306060b4c19c83f50a920a6461240498002007c02382770295011e000801f002e011ca88816a808f00a4000804718ca050402481711ade080a024d2c9002d011e00380290002005c2a0951101b2073416890bd0526208c40588ed09264d12003c001000e005a014c02903ce005c00086090eaa544401c81648053005c014951102c900a60148c6504ee089a014c50d000209240fe8141044e005ca88827702c900960e48d6f03ed000600b8113002e000417a8046800300a400b951102ca0bdc2868237000200940688541017a1a0c31786250092056c11a80a1059e4c14113824703fa1b6c0a340498c4a18bc24f86730a1a08d4050869906463054060825903fa0fd44378bc7173a1e643538812805300040748028808f1a64034402980020bdc16780170d3254440b58ccd02e201f43d44001804a034434c832305ea005c0149511000100a60f38303037600a4021d661025d00a6272850f17410096b0e80178d3201640128029002e0484806805d0526010c17b81f3064608742458add17b22c02021c0590242151c0639009001100a634c802903f20172020c55907fd00a602c8029179a04e4632824903e500a61778547005206dc5db8008807f0254013400d807e0a4c0cd92dd001900f6476852b028d00b60898058803f419402c4005803e00b4319850f20da007c002802d808600b45be801e805b010c00f803d03164b24281802d0082180c2bc806700b6516ca98913a808700f48a6818a8083007c01e8b77031500f601e8041032d00f601e801f00862c6c0c94043803e180c00f802d03e204dc28784e500c2155434c80430a7e4e1c2968c7904461eb4434808f019208bc116861918e23114346841902bd00f601e804184aa007a01ec02d03e2154c0c884a1026e2d8c0cb402dacc2007a013c2d72999004600c81f3014a016416f802d004e007405281250b32004400980fb007a0b54a27403d80b2042c01e80a8802300b40088027003a0294092859900b2042c05180e50c56159c02080d50bda22c4b3a81ac80830294092859904f100b6052806b003a07a42ac80270132029402c810b16f601da008c02d038600740f480a5024a16642f692e3116200441d3402d804e029409285990bda000e45888bb1f7e1f0c0014027814a009c28b802d002600640f982f300b20d7c09285991e3e317c9d784e10c321efc4138041284a170c2e485f30f0e03ca020c0a50a2e004c013801d024a166462f86191e3e138400c81f305e6012402c80bf00de0aec2d99298805b049402c810b0dbe1bac1d585b4804f029428b8013003207cc013801d03d2594c0a64027838600740f480a5024a166402c802709fe50942db85590bda07ac9884027814a016408583ab003a07a406d8555003207cc05280590082004c1798049017e01bc0928173005a1b449158027043e186427080468083070c05281250b3216bc623817280330064052403b97a2033a00cc0190076014402c810b0152049402a85af0081015602c810b01520b4c082805503a204ac12f801d01ba091c049405180760e6c02c403b803200ec028804900b201bc08581250a2e0074004851f01fa2d5480190eb228a02d2028c05902160414028807385b60b4c03b405180b2041400c810b00a201dc8a6804080a3006401d805100d745340094051824a16641db8c60807704942cc8059021602a401d810501320b84a224041803a01d201dc059021602a4245809b10be0204206803b03c6026455e859d00b2042c0e290cd059e0d4c13780b900261384417403b80d6004c2858fc48033029400c803b00b2042c112840d024e0be201dc059024a16bc00980430b3201bc0858097007601dc28a92ad051217b445c88b5117620e44368805049e12ec86f82fb0c32079456f403b80b2042c0928097007608e200cc0a5024a166402c810b0032041401d9445081a078c02c810b00760494112807702e6122c1be80411706054c5c3404180b2042c20682f88033029400c805100810066035914d003101ae2578547001101562a3942080a3029402c810b00760894206805103c60be455a4051824a166402c806f2bee400400984e120f9010602c806f024a0894206804102e6078c1be80510032012c2858d2f016e0402028c03f06fa0164085803b0da2) (ReplayFast.packedGroup 6 0xa4000800509e200240e085bf0ace008400b832b0032150c017863104861a32014c021002608ac00d40238002006c01086990046042c01380310ce600aa00cc01902f1006e000939f0035008e000800901d9006e000832b000e007400d8009038601c40f481790216009c01481f32ac218641e68099006a008c0e085bf040d008e00086730ab201e424f955924a221a42db8023097100a6003801d03d219cc2ac8009038601c4124957501321fe4569917b00f1006e0aa8000802f005c00040098002008401d84fd0ace00b461b8653065605e400d900f0c9a50942df818d033a00240238001004207cc00e8479005a194c1958179201e193403d91bd0f1a244c2e780290c1a01240b0803d048207fc8998f9f07d9012623c94fd035e1b849be402983c600a41ca80d2808f00040028021003a0cac0bc802d007630dc32985670036403c32684fd284a16fc0ce847900f6002417682e52ac21d9cb3c80b30c32196c009961305f61b4402385590301011e24f86d10136060463e817280770004010801d001223c401d81f305da55843b384972cf231b430c878508f2004cb1486d101d500ee000801d0216009c016832b02f200ec06d80ff0062515411587550083004c0be87cc8077000400e810b004e024407c81e9039603ac018915728aa473c13687b90f7a1c243ab801310ea1ec4436859b0b0257545ab80c8805b000401d8091037e06f2004c021001100a624c82b51c4500869cf8000800b02fc000c029000214fc010400180020014014802d0c0623d42cc9445005a00a430188f50b5206ac2878bfb00320b3c29f938480670bf4aee402180423584014402d805214fc6b0803300020014016804102fe05ec0ac822680830004002804102de059485087c10f721e646668673074e0b548c5404180025704002403380522c6c010402d80522ddc014853d0a06543c025802080574ee483c402980b20074010c001004200ac014818e8057001428492cb25ee01942cc93ce80530004002822b0051008629f88ed000200640108005004e00c4014855f045648cc0ab4021800a009c318823f0b3200ac01091df0eaa0b3c0d485ea805718c4287853f0af60464335866106aa1cac5db4029805200040024029805205dc0138063025a14fc015816f15a64b24281813102f6066c0eb9679040900ae031802902ee009c1939661041500a6061832b16fa018a013c0110a7e010401381bb0ac600cc0234027802200a4008853f00920134015802d0ba2009c115824a809b446c008404996da0042023c0290021010e16a920080830294152804304960104015822b004d010e9cf8028808300a4195837300ae07640be82a500520dcc12592c90f9a46bc3aa82ed0296076c1be82250082078c06b82b28053143c301802880830004020810901490106b0e80a4807f00dc27286d9246a134a01ec05f089e07ca019c10f2a2900b62878010805706945af816a805314fc92b857f00020462013c001032500962b1926a80330954301801900ae0284077941b0461006619583b90c061bcc3bc83af0f16217404e4017807602440de401581ba486c0494007800e002c9038001003e004c24f8009003a039c0d6811b002a19cc020400b800e481c0098009003a00640058133019604ac17a801d026618243aa80388017561c003400980161d5490380010026127c00e8007081a151c00c803700120134a5981d11b8e04d4942814301e205b42cc87150be622d443684b709c2139401d86db05660a9c07f400b8a8e007c0e88007081a0004a598dc7028617942f3804d01e2098400b800b034e36f2005c007003a000400f81d10a8e1034a598dc7028617942f3804d01e2098400581bd1b79002e00092070026127c00f81d10a8e001ca59848b020a02940a082cf026a013418186730ab255648c280250f5a1fec434800b068208540448eec804b20cc41b90c1100217b40538214803f151c9038008802f481c2a382ef02820022003d2070002005c08480070a5a548200bc1f30a8e31940044007800e07cc17b85472995001e0a88001803e00b40038001049600a40138001002e00ac09882f5009e02f401282890c66198c650866b1a0a19ec27c809e804b000400b802b026251640bb820509160bd4003813f00520b4c016824b03360094019868f0c7a094481f8c1c80672f5c33f83e3168100ae014802506ee0004016824b000e00ac0ea82010252272c7ee87d680570004016824b000e066c1128025027e081408894a1042251e41ca839d07621b8416b8405048a0bbc0bb829309162d0a014c001002e0a540bb92850262001c016824b0052081417b802a8053000400b829502ee00b4125928502620a4c0128377000e00cc01f4025800e0004016824b0066005c012811502ee00a4102803d250a04c4149837d007d00f60008029040a00b41258007002e00940cd811502ee04fc068803d008604c41be82dd168e2c5c60d40438052001c0008017004a0454068820502ee122c016824b0336446c0b786090eaa1684459403d85120a4cb1d81308053000401e813100524a1201ec2f70002005c012811502ee00b41258007005200ae201816f001b168469b88b50f621f6c0064029800200b41258007004f07548738200804b0004016824b000e009410282f728be40240ea816f0b42))) (q (q (ReplayFast.packedGroup 4 0x7840f681e90aaa18cc3398303006a00ec0e981f300064cdc01c9323230a21a43ab87590436032405d88cc8077007400a81e9002219cc2aa84e5006e018425081df108a06143d79248806b007400a81e9002219cc2aa805309ca01848bd9337079a20143db886903e645fc77681350385009600a80070131005600884c7006200d401291cf0026489c00e80c50f860052012c01d239e00941158012806b2104009801d006a18cc036801109ca08940188061018a4a3478f87c10f721ef42cc859b10ae21d43d8886d2baa434c01f8289032a1c9c0c2941903e60ddc24582e108522e5499b4035844a00440188025018a15543dc87bd10ea1ec4420801309ca4a3478f95d521a64cac2c0402f801223b2001c00300e5000600195a3000100b661b80008057000c0914029800606d2012c0030359008e0018e9c8043000c0b3401b8006035200cc10d0001005e0018076801f042400040098ac60002002c0250001000e000802100060024002825d0265000e0108003002e07ca001c00103d6008400e801b000a042c01380310186002417680190126455c0e380030be251343e087b9041e1ff43aa800f101e3efc10983a309020fbc22783771aae08ea00cc1eb00420074002801b240641dc0c040178002006c08580270516455a002c6990046) (ReplayFast.packedGroup 3 0x7400880090006002e0088045000600142cc85a125ee095a004c2c100020602003c00102e500160008021000a00242d08027000e002a004c0830021001600480050022001cb3f80168017011400b400980525874014800f0046006401391570f7e209c40085ed0be21664301803280070024573400180160004001801101b600c400d80150346007402180fe802b000400180110036002c06d83f1108218640b180dc8017000c000800b003500060088083003a001c01580010059000e00a8003000e005a001d1cf000e004c00a800300223f8c3d78821003a42f40f440038026001c012801d0022139401b80150942)) (q (ReplayFast.packedGroup 2 0x1497b85990006011400340038006001497b85990c62150c0088001003e066c00581ef00e205f48fe88b2800b000c000801f000a001c03c85a10022066c81b85ec800b00740008013275e1ee408b95c10025000e0018001003e0024038800703de001424581f30ece00441e68099001a0102004c003000a) (ReplayFast.packedGroup 0 0x600bc00040038a7e0006000801f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43246 : (runProg 6 (evenMask 217) (s43246,get4 s43246 0) p43246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h46 h47 h52 h54 h80 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u46 (R u16 Z2439 16) 46) 47)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),Z4372,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1483,(R (R Z5191 u14 14) u124 124),Z1483,Z1483⟩,⟨(R u47 (R Z2408 u45 45) 47),Z6715,(R u47 (R Z2408 u45 45) 47),(R u47 (R Z2408 u45 45) 47)⟩⟩,⟨⟨Z139,Z3654,Z139,Z139⟩,⟨(R u91 Z979 91),(R Z4652 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,Z5953,Z1606,Z1606⟩,⟨(R u101 Z2740 101),Z6908,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z350,Z3859,Z350,Z350⟩,⟨(R u21 Z1151 21),(R Z4815 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 Z1854 116),Z6105,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2948 57),Z7180,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4123 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1329,(R Z5088 u14 14),Z1329,Z1329⟩,⟨(R Z2063 u120 120),Z6364,(R Z2063 u120 120),(R Z2063 u120 120)⟩,⟨(R u128 Z3306 128),Z7658,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z872 65),(R Z4444 u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1518,(R Z5324 u124 124),Z1518,Z1518⟩,⟨(R (R Z2563 u52 52) u54 54),Z6746,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z177,Z3697,Z177,Z177⟩,⟨Z1021,(R Z4720 u120 120),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5981,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2811,Z6974,Z2811,Z2811⟩⟩,⟨⟨(R Z404 u80 80),Z3882,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1196 u85 85),(R Z4853 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1890 101),Z6137,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7246,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4164 u14 14) u48 48),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1363 27),(R Z5105 u14 14),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2135 46),Z6456,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z911,Z4512,Z911,Z911⟩,⟨Z1540,(R Z5457 u48 48),Z1540,Z1540⟩,⟨Z2594,Z6794,Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3754,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1051 21),(R (R Z4759 u8 8) u14 14),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1761,Z6000,Z1761,Z1761⟩,⟨(R Z2857 u120 120),Z7044,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z462,(R Z3998 u8 8),Z462,Z462⟩,⟨(R Z1222 u8 8),Z4937,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1935 101),Z6196,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z3123 57),Z7343,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z647,Z4224,Z647,Z647⟩,⟨(R u91 Z1388 91),(R Z5129 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2200 108),Z6501,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,(R Z4580 u124 124),Z934,Z934⟩,⟨(R u27 Z1560 27),(R Z5582 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z6840,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1109,(R Z4788 u8 8),Z1109,Z1109⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R u121 Z2931 121),Z7108,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z502,(R Z4052 u14 14),Z502,Z502⟩,⟨(R Z1252 u120 120),(R Z5060 u14 14),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u101 Z1987 101),Z6250,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u118 Z3193 118),Z7514,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z722 u110 110),Z4308,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1421 91),(R Z5171 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6562,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z4392,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1498 u85 85),Z5212,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2497 57),Z6721,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z161,Z3661,Z161,Z161⟩,⟨Z989,(R Z4668 u48 48),Z989,Z989⟩,⟨Z1617,Z5957,Z1617,Z1617⟩,⟨(R u118 Z2798 118),Z6922,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨Z383,Z3863,Z383,Z383⟩,⟨(R u21 Z1162 21),(R Z4826 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6121,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2952 57),Z7205,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4132 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1345,(R Z5092 u14 14),Z1345,Z1345⟩,⟨(R Z2086 u45 45),Z6369,(R Z2086 u45 45),(R Z2086 u45 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7695,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R Z4460 u124 124),Z887,Z887⟩,⟨(R Z1526 u14 14),Z5421,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u116 Z2571 116),Z6753,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z181,Z3718,Z181,Z181⟩,⟨Z1027,(R Z4736 u8 8),Z1027,Z1027⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5986,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2817,Z6984,Z2817,Z2817⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3978 u8 8) u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1200 u85 85),(R (R Z4864 u8 8) u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1894 101),Z6161,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7257,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z605,(R (R Z4178 u14 14) u124 124),Z605,Z605⟩,⟨(R u27 Z1371 27),(R (R Z5111 u14 14) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2147 108),Z6461,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3347⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,(R Z4528 u48 48),Z920,Z920⟩,⟨Z1544,(R Z5485 u124 124),Z1544,Z1544⟩,⟨(R Z2618 u52 52),Z6798,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3763,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4765 u8 8) u14 14) u124 124),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1773,Z6024,Z1773,Z1773⟩,⟨(R (R Z2882 u52 52) u54 54),Z7056,(R (R Z2882 u52 52) u54 54),(R (R Z2882 u52 52) u54 54)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4006 u8 8),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1228,Z4954,Z1228,Z1228⟩,⟨Z1958,Z6201,Z1958,Z1958⟩,⟨(R u121 Z3138 121),Z7353,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z666,Z4248,Z666,Z666⟩,⟨(R u91 Z1392 91),(R (R Z5135 u14 14) u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2250 108),Z6525,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z941 27),Z4600,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1571 27),Z5599,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z6861,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3828,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u118 Z1134 118),(R Z4799 u8 8),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1831,Z6067,Z1831,Z1831⟩,⟨(R u121 Z2935 121),Z7118,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z508,Z4076,Z508,Z508⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5072 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2000 101),Z6261,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u118 Z3202 118),Z7529,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u16 Z727 16),Z4320,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1426 91),(R (R Z5176 u14 14) u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2325 u110 110) u111 111),Z6570,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u16 (R Z800 u14 14) 16) u48 48),(R Z4408 u120 120),(R (R u16 (R Z800 u14 14) 16) u48 48),(R (R u16 (R Z800 u14 14) 16) u48 48)⟩,⟨Z1502,Z5230,Z1502,Z1502⟩,⟨(R u121 Z2523 121),Z6731,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z165,Z3668,Z165,Z165⟩,⟨Z1000,Z4688,Z1000,Z1000⟩,⟨(R u128 Z1641 128),Z5963,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R u118 Z2802 118) u120 120),Z6948,(R (R u118 Z2802 118) u120 120),(R (R u118 Z2802 118) u120 120)⟩⟩,⟨⟨Z391,Z3873,Z391,Z391⟩,⟨Z1173,(R (R Z4831 u8 8) u48 48),Z1173,Z1173⟩,⟨(R u108 Z1862 108),Z6126,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2956 57),Z7227,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4140 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1352,(R Z5096 u14 14),Z1352,Z1352⟩,⟨(R u121 Z2102 121),Z6393,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3319,Z7733,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,Z4476,Z901,Z901⟩,⟨Z1530,Z5433,Z1530,Z1530⟩,⟨(R u118 (R u116 Z2579 116) 118),Z6762,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨Z188,Z3742,Z188,Z188⟩,⟨(R u116 Z1031 116),(R (R Z4751 u8 8) u14 14),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1726,Z5992,Z1726,Z1726⟩,⟨Z2830,Z6999,Z2830,Z2830⟩⟩,⟨⟨Z429,(R Z3983 u8 8),Z429,Z429⟩,⟨Z1205,(R (R Z4890 u8 8) u120 120),Z1205,Z1205⟩,⟨(R u101 Z1898 101),Z6178,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7311,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4188 u14 14),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1379 91),(R Z5115 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),Z6486,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,(R Z4544 u124 124),Z924,Z924⟩,⟨Z1549,(R Z5528 u120 120),Z1549,Z1549⟩,⟨(R u116 Z2627 116),Z6820,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z287,Z3778,Z287,Z287⟩,⟨(R u21 Z1096 21),(R Z4770 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1788,Z6040,Z1788,Z1788⟩,⟨(R u57 Z2923 57),Z7066,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4022 u8 8) u48 48),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1235,(R Z4963 u124 124),Z1235,Z1235⟩,⟨(R u37 Z1962 37),Z6225,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z3150 121),Z7368,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z702,Z4268,Z702,Z702⟩,⟨(R u27 Z1397 27),(R (R Z5144 u14 14) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z6534,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),Z4616,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1585 91),(R Z5610 u48 48),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2714 37),Z6890,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z333,Z3833,Z333,Z333⟩,⟨Z1138,(R Z4803 u8 8),Z1138,Z1138⟩,⟨(R u108 Z1846 108),Z6071,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2940 121),Z7128,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5077 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),Z6354,(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨(R Z3233 u64 64),Z7633,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u47 (R u16 Z733 16) 47),Z4332,(R u47 (R u16 Z733 16) 47),(R u47 (R u16 Z733 16) 47)⟩,⟨(R u21 Z1449 21),(R Z5181 u14 14),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46) u48 48),Z6594,(R (R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46) u48 48),(R (R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46) u48 48)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4424,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1509,Z5313,Z1509,Z1509⟩,⟨Z2541,Z6737,Z2541,Z2541⟩⟩,⟨⟨Z173,Z3691,Z173,Z173⟩,⟨(R Z1014 u52 52),Z4704,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1650 128),Z5973,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2806,Z6957,Z2806,Z2806⟩⟩,⟨⟨(R Z400 u80 80),Z3877,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1184,(R Z4843 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1880 37),Z6132,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2980 121),Z7236,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4152 u14 14),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1356,(R Z5100 u14 14),Z1356,Z1356⟩,⟨Z2117,Z6451,Z2117,Z2117⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z4496,Z907,Z907⟩,⟨Z1535,Z5443,Z1535,Z1535⟩,⟨(R u116 Z2583 116),Z6769,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z192,Z3747,Z192,Z192⟩,⟨(R u116 Z1035 116),(R (R Z4755 u8 8) u14 14),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1735 u38 38),Z5996,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2853 u120 120),Z7039,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3992 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1212,(R Z4908 u14 14),Z1212,Z1212⟩,⟨(R u101 Z1903 101),Z6186,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z3110 57),Z7333,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z4204,(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1383 91),(R (R Z5123 u14 14) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2181 47),Z6496,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3604,Z88,Z88⟩,⟨Z930,(R Z4564 u48 48),Z930,Z930⟩,⟨Z1553,Z5546,Z1553,Z1553⟩,⟨(R u116 Z2676 116),Z6830,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z295,Z3786,Z295,Z295⟩,⟨(R u21 Z1101 21),(R (R Z4777 u8 8) u48 48),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1813,Z6048,Z1813,Z1813⟩,⟨(R u57 Z2927 57),Z7086,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z497,(R (R Z4036 u8 8) u120 120),Z497,Z497⟩,⟨Z1244,Z4981,Z1244,Z1244⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6238,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u46 Z3177 46),Z7504,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R Z718 u80 80),Z4292,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1401 27),(R Z5159 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z6538,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),(R Z4636 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1592 91),(R (R Z5770 u48 48) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u118 (R u101 Z2729 101) 118),Z6899,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨Z346,Z3840,Z346,Z346⟩,⟨(R Z1142 u85 85),(R (R Z4809 u8 8) u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u116 Z1850 116),Z6095,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2944 121),Z7143,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4108 u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1318,(R (R Z5084 u14 14) u120 120),Z1318,Z1318⟩,⟨Z2059,Z6360,Z2059,Z2059⟩,⟨(R Z3263 u111 111),Z7643,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u47 Z742 47),(R Z4355 u120 120),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u21 Z1461 21),(R (R (R Z5187 u14 14) u120 120) u124 124),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R u47 (R Z2403 u45 45) 47) u48 48),Z6622,(R (R u47 (R Z2403 u45 45) 47) u48 48),(R (R u47 (R Z2403 u45 45) 47) u48 48)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3473,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4376,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1494 u85 85),(R Z5192 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6717,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨Z141,Z3656,Z141,Z141⟩,⟨(R u91 Z980 91),(R Z4656 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1608,Z5954,Z1608,Z1608⟩,⟨(R u118 Z2786 118),Z6909,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z352,Z3860,Z352,Z352⟩,⟨(R u21 Z1152 21),(R Z4816 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z1855 108),Z6106,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2949 57),Z7186,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4124 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1330,(R Z5089 u14 14),Z1330,Z1330⟩,⟨Z2064,Z6365,Z2064,Z2064⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7665,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z878 u85 85),Z4448,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1521 u14 14),(R Z5383 u48 48),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R (R Z2567 u52 52) u54 54),Z6748,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z178,Z3706,Z178,Z178⟩,⟨(R u116 Z1022 116),(R Z4724 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5982,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2813,Z6980,Z2813,Z2813⟩⟩,⟨⟨(R Z405 u80 80),Z3883,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1197 u85 85),(R (R Z4855 u8 8) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1891 101),Z6138,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7248,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z593,(R Z4168 u14 14),Z593,Z593⟩,⟨(R u27 Z1367 27),(R Z5107 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u46 Z2136 46),Z6457,(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3340⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z914,Z4516,Z914,Z914⟩,⟨Z1541,Z5462,Z1541,Z1541⟩,⟨Z2606,Z6795,Z2606,Z2606⟩⟩,⟨⟨Z247,Z3755,Z247,Z247⟩,⟨(R u21 Z1057 21),(R (R Z4760 u8 8) u14 14),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1762,Z6021,Z1762,Z1762⟩,⟨Z2869,Z7045,Z2869,Z2869⟩⟩,⟨⟨Z463,(R Z4000 u8 8),Z463,Z463⟩,⟨(R Z1224 u8 8),Z4941,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6197,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u121 Z3132 121),Z7344,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z648,(R Z4228 u48 48),Z648,Z648⟩,⟨(R u91 Z1389 91),(R (R Z5131 u14 14) u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2205 108),Z6502,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z935,Z4584,Z935,Z935⟩,⟨(R u27 Z1565 27),Z5587,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z6846,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3824,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1112,(R Z4789 u8 8),Z1112,Z1112⟩,⟨Z1819,Z6064,Z1819,Z1819⟩,⟨(R u121 Z2932 121),Z7109,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z504,Z4056,Z504,Z504⟩,⟨(R Z1253 u120 120),(R Z5061 u14 14),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u101 Z1988 101),Z6254,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u128 (R u118 Z3195 118) 128),Z7520,(R u128 (R u118 Z3195 118) 128),(R u128 (R u118 Z3195 118) 128)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4312,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1422 91),(R (R Z5172 u14 14) u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6563,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u16 Z783 16),(R Z4396 u48 48),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1499 u85 85),(R Z5215 u48 48),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2499 57),Z6722,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z162 u8 8),Z3663,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z990,(R Z4672 u48 48),Z990,Z990⟩,⟨(R u16 Z1620 16),Z5958,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u118 Z2799 118),Z6923,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨Z385,Z3864,Z385,Z385⟩,⟨(R u21 Z1163 21),(R Z4827 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 Z1859 108),Z6122,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2953 57),Z7206,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4134 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,(R Z5093 u14 14),Z1347,Z1347⟩,⟨(R u121 Z2093 121),Z6370,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7697,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z4464,Z894,Z894⟩,⟨Z1527,(R Z5427 u120 120),Z1527,Z1527⟩,⟨(R u118 Z2573 118),Z6754,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨Z184,Z3719,Z184,Z184⟩,⟨(R u116 Z1028 116),(R Z4737 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5989,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2821,Z6990,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3979 u8 8) u14 14),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1201,(R (R Z4869 u8 8) u48 48),Z1201,Z1201⟩,⟨(R u101 Z1895 101),Z6162,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7263,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4180 u14 14) u124 124),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1372 27),(R (R Z5112 u14 14) u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2152,Z6462,Z2152,Z2152⟩,Z3349⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,Z4532,Z921,Z921⟩,⟨Z1545,(R (R Z5491 u48 48) u124 124),Z1545,Z1545⟩,⟨(R u116 Z2621 116),Z6804,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3773,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4766 u8 8) u14 14),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1774,Z6030,Z1774,Z1774⟩,⟨(R (R Z2884 u52 52) u64 64),Z7058,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4008 u8 8),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1230,Z4955,Z1230,Z1230⟩,⟨(R u37 Z1959 37),Z6202,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z3143 121),Z7354,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z668,Z4256,Z668,Z668⟩,⟨(R u91 Z1393 91),(R Z5136 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2253 108),Z6526,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z945 27),Z4604,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1572 27),(R Z5601 u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z6884,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨(R Z326 u5 5),Z3829,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1135,(R Z4800 u8 8),Z1135,Z1135⟩,⟨(R (R Z1842 u44 44) u52 52),Z6068,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2937 121),Z7119,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5073 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2011,Z6262,Z2011,Z2011⟩,⟨Z3211,Z7531,Z3211,Z3211⟩⟩,⟨⟨(R u47 (R u16 Z728 16) 47),Z4324,(R u47 (R u16 Z728 16) 47),(R u47 (R u16 Z728 16) 47)⟩,⟨(R u91 Z1428 91),(R (R Z5177 u14 14) u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48),Z6571,(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48),(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R Z4412 u124 124),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨Z1504,(R Z5231 u120 120),Z1504,Z1504⟩,⟨(R u121 Z2529 121),Z6732,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z166 u8 8),Z3670,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1001,Z4692,Z1001,Z1001⟩,⟨Z1643,Z5964,Z1643,Z1643⟩,⟨(R (R u118 Z2803 118) u120 120),Z6949,(R (R u118 Z2803 118) u120 120),(R (R u118 Z2803 118) u120 120)⟩⟩,⟨⟨Z392,Z3874,Z392,Z392⟩,⟨Z1180,(R Z4836 u8 8),Z1180,Z1180⟩,⟨(R u116 Z1863 116),Z6129,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2977 121),Z7228,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z560,(R Z4144 u14 14),Z560,Z560⟩,⟨Z1353,(R Z5097 u14 14),Z1353,Z1353⟩,⟨(R u121 Z2106 121),Z6394,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3321,Z7739,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,Z4480,Z904,Z904⟩,⟨Z1531,(R Z5436 u48 48),Z1531,Z1531⟩,⟨(R u118 (R u116 Z2580 116) 118),Z6765,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨Z189,Z3743,Z189,Z189⟩,⟨Z1032,(R (R Z4752 u8 8) u14 14),Z1032,Z1032⟩,⟨Z1732,Z5993,Z1732,Z1732⟩,⟨Z2832,Z7001,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z434 65),(R Z3988 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,(R (R Z4901 u8 8) u124 124),Z1206,Z1206⟩,⟨(R u101 Z1899 101),Z6179,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7312,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z618,Z4192,Z618,Z618⟩,⟨(R u91 Z1380 91),(R Z5116 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2163,Z6487,Z2163,Z2163⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3599,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4548,Z926,Z926⟩,⟨Z1550,Z5532,Z1550,Z1550⟩,⟨(R u116 Z2630 116),Z6821,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z288,Z3780,Z288,Z288⟩,⟨(R u21 Z1097 21),(R Z4771 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1789,Z6045,Z1789,Z1789⟩,⟨(R u57 Z2924 57),Z7083,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z488,(R (R Z4024 u8 8) u48 48),Z488,Z488⟩,⟨Z1238,Z4964,Z1238,Z1238⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6226,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨Z3155,Z7375,Z3155,Z3155⟩⟩,⟨⟨Z703,Z4272,Z703,Z703⟩,⟨(R u27 Z1398 27),(R Z5146 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2260 108),Z6535,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z959,Z4620,Z959,Z959⟩,⟨(R u91 Z1586 91),(R Z5618 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6891,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨(R u118 Z1139 118),(R Z4804 u8 8),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u116 Z1847 116),Z6072,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2941 121),Z7129,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4096 u48 48),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5079 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),Z6355,(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨(R u128 Z3239 128),Z7634,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u47 (R u16 Z734 16) 47),Z4336,(R u47 (R u16 Z734 16) 47),(R u47 (R u16 Z734 16) 47)⟩,⟨Z1451,(R Z5182 u14 14),Z1451,Z1451⟩,⟨(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),Z6595,(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4428,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1511,Z5314,Z1511,Z1511⟩,⟨Z2551,Z6738,Z2551,Z2551⟩⟩,⟨⟨Z174,Z3692,Z174,Z174⟩,⟨Z1016,Z4708,Z1016,Z1016⟩,⟨(R Z1653 u80 80),Z5974,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2807,Z6971,Z2807,Z2807⟩⟩,⟨⟨(R Z401 u80 80),Z3879,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1193,(R Z4847 u8 8),Z1193,Z1193⟩,⟨(R u37 Z1883 37),Z6133,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2981 121),Z7238,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4154 u14 14),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1357,(R Z5101 u14 14),Z1357,Z1357⟩,⟨(R u46 Z2122 46),Z6453,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R Z4500 u120 120),Z908,Z908⟩,⟨Z1537,(R Z5447 u48 48),Z1537,Z1537⟩,⟨(R u118 Z2584 118),Z6770,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z193,Z3749,Z193,Z193⟩,⟨Z1036,(R (R Z4756 u8 8) u14 14),Z1036,Z1036⟩,⟨(R Z1737 u38 38),Z5997,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2854 u120 120),Z7041,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3994 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1214,(R Z4909 u14 14),Z1214,Z1214⟩,⟨(R u101 Z1904 101),Z6188,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z3112 57),Z7334,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z4207,(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1384 91),(R (R Z5124 u14 14) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2188 47),Z6497,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z931,Z4568,Z931,Z931⟩,⟨(R u27 Z1554 27),(R Z5547 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2677 116),Z6831,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z296,Z3787,Z296,Z296⟩,⟨(R u21 Z1103 21),(R Z4784 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1814,Z6054,Z1814,Z1814⟩,⟨(R u57 Z2928 57),Z7087,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z498,(R (R Z4040 u8 8) u124 124),Z498,Z498⟩,⟨(R Z1249 u120 120),(R Z4995 u48 48),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6240,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R (R Z3180 u54 54) u64 64),Z7510,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4296,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u27 Z1402 27),(R (R Z5162 u14 14) u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6539,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),(R Z4640 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),(R Z5829 u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u118 (R u101 Z2732 101) 118),Z6903,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨Z347,Z3841,Z347,Z347⟩,⟨Z1148,(R (R Z4810 u8 8) u124 124),Z1148,Z1148⟩,⟨Z1851,Z6096,Z1851,Z1851⟩,⟨(R u121 Z2945 121),Z7150,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4112 u124 124),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1321,(R (R Z5085 u14 14) u124 124),Z1321,Z1321⟩,⟨(R Z2060 u120 120),Z6361,(R Z2060 u120 120),(R Z2060 u120 120)⟩,⟨(R u128 Z3293 128),Z7644,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u47 Z744 47),(R Z4356 u120 120),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u21 Z1467 21),(R (R Z5188 u14 14) u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R u47 (R Z2404 u45 45) 47) u48 48),Z6624,(R (R u47 (R Z2404 u45 45) 47) u48 48),(R (R u47 (R Z2404 u45 45) 47) u48 48)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3475,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4380,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1495 u85 85),Z5208,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),Z6719,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z149,Z3658,Z149,Z149⟩,⟨(R u91 Z982 91),(R (R Z4660 u48 48) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u16 Z1609 16),Z5955,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u118 Z2788 118),Z6915,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨Z1158,(R (R Z4819 u8 8) u48 48),Z1158,Z1158⟩,⟨(R u116 Z1856 116),Z6113,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2950 57),Z7203,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4126 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1331,(R Z5090 u14 14),Z1331,Z1331⟩,⟨(R u57 Z2067 57),Z6366,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7688,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z4452,Z883,Z883⟩,⟨(R Z1524 u14 14),Z5419,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u118 (R u116 Z2568 116) 118),Z6750,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩⟩,⟨⟨Z179,Z3708,Z179,Z179⟩,⟨(R u116 Z1025 116),(R Z4728 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5984,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2815,Z6982,Z2815,Z2815⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨(R Z1198 u85 85),(R (R Z4856 u8 8) u124 124),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1892 101),Z6139,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7249,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4172 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1368 27),(R (R Z5108 u14 14) u48 48),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2141 u44 44),Z6458,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z916,Z4520,Z916,Z916⟩,⟨Z1542,(R Z5466 u48 48),Z1542,Z1542⟩,⟨Z2613,Z6796,Z2613,Z2613⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3756,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R (R Z4761 u8 8) u14 14) u48 48),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1763,Z6022,Z1763,Z1763⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),Z7051,(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z469,(R Z4002 u8 8),Z469,Z469⟩,⟨(R Z1225 u8 8),Z4952,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1938 101),Z6198,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z3136 121),Z7345,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z656,(R Z4240 u120 120),Z656,Z656⟩,⟨(R u91 Z1390 91),(R Z5132 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2211,Z6503,Z2211,Z2211⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z4588,Z936,Z936⟩,⟨(R u27 Z1566 27),(R Z5591 u48 48),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R u116 Z2696 116) u120 120),Z6848,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3826,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1132,(R (R Z4792 u8 8) u48 48),Z1132,Z1132⟩,⟨Z1822,Z6065,Z1822,Z1822⟩,⟨(R u121 Z2933 121),Z7110,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z506,Z4060,Z506,Z506⟩,⟨Z1254,(R (R Z5066 u14 14) u48 48),Z1254,Z1254⟩,⟨(R u101 Z1996 101),Z6257,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u128 Z3197 128),Z7522,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z724,Z4316,Z724,Z724⟩,⟨(R u91 Z1423 91),(R (R (R Z5174 u14 14) u48 48) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z6564,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4404,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1500,Z5226,Z1500,Z1500⟩,⟨Z2511,Z6723,Z2511,Z2511⟩⟩,⟨⟨(R Z163 u8 8),Z3665,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z992,(R Z4680 u120 120),Z992,Z992⟩,⟨(R Z1628 u64 64),Z5960,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R u118 Z2800 118) u120 120),Z6924,(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨(R u21 Z1164 21),(R Z4828 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u116 Z1860 116),Z6124,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2954 57),Z7207,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4136 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1348,(R Z5094 u14 14),Z1348,Z1348⟩,⟨(R u121 Z2096 121),Z6371,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7703,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z896,Z4468,Z896,Z896⟩,⟨Z1528,Z5431,Z1528,Z1528⟩,⟨(R u118 Z2574 118),Z6755,(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨Z185,Z3721,Z185,Z185⟩,⟨Z1029,(R Z4738 u8 8),Z1029,Z1029⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5990,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2824,Z6992,Z2824,Z2824⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3980 u8 8) u14 14),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1202,(R (R (R Z4886 u8 8) u48 48) u124 124),Z1202,Z1202⟩,⟨(R u101 Z1896 101),Z6164,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7270,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4183 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1377 27),(R Z5113 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),Z6464,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z4536,Z922,Z922⟩,⟨Z1546,Z5510,Z1546,Z1546⟩,⟨(R u116 Z2623 116),Z6818,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z284,Z3775,Z284,Z284⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4767 u8 8) u14 14),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1786,Z6034,Z1786,Z1786⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),Z7059,(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4012 u8 8),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1232,Z4957,Z1232,Z1232⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6203,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z3144 121),Z7360,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z669,Z4260,Z669,Z669⟩,⟨(R u27 Z1395 27),(R Z5137 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2254 108),Z6528,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3388⟩⟩,⟨⟨⟨Z113,Z3635,Z113,Z113⟩,⟨(R u27 Z947 27),(R Z4608 u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1580 91),(R Z5604 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2700,Z6887,Z2700,Z2700⟩⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,⟨(R u118 Z1136 118),(R Z4801 u8 8),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6069,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2938 121),Z7120,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z510,Z4084,Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5074 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z6285,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨(R u47 Z3225 47),Z7537,(R u47 Z3225 47),(R u47 Z3225 47)⟩⟩,⟨⟨(R u16 Z729 16),Z4327,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1446 u124 124),(R (R Z5179 u14 14) u120 120),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46) u48 48),Z6572,(R (R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46) u48 48),(R (R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46) u48 48)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3508,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),Z4416,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨Z1505,Z5234,Z1505,Z1505⟩,⟨(R u121 Z2532 121),Z6734,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z167 u8 8),Z3689,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1003,(R Z4696 u120 120),Z1003,Z1003⟩,⟨(R u128 Z1645 128),Z5965,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u118 Z2804 118),Z6950,(R u118 Z2804 118),(R u118 Z2804 118)⟩⟩,⟨⟨Z395,Z3875,Z395,Z395⟩,⟨Z1182,(R Z4838 u8 8),Z1182,Z1182⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6130,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2978 121),Z7229,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z565,(R Z4148 u14 14),Z565,Z565⟩,⟨Z1354,(R (R Z5098 u14 14) u120 120),Z1354,Z1354⟩,⟨(R u121 Z2109 121),Z6449,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3322,Z7746,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z905,(R Z4488 u48 48),Z905,Z905⟩,⟨Z1533,(R Z5439 u120 120),Z1533,Z1533⟩,⟨(R u116 Z2581 116),Z6767,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z190,Z3745,Z190,Z190⟩,⟨(R u116 Z1033 116),(R (R Z4753 u8 8) u14 14),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1733 u38 38),Z5994,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2849,Z7007,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z437 65),(R Z3990 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1208,(R Z4905 u14 14),Z1208,Z1208⟩,⟨(R u101 Z1901 101),Z6180,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3105,Z7318,Z3105,Z3105⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4194,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1381 91),(R (R Z5120 u14 14) u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2168 u110 110),Z6488,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,Z4556,Z927,Z927⟩,⟨Z1551,Z5536,Z1551,Z1551⟩,⟨Z2632,Z6827,Z2632,Z2632⟩⟩,⟨⟨Z293,Z3782,Z293,Z293⟩,⟨(R u21 Z1098 21),(R Z4772 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1791,Z6046,Z1791,Z1791⟩,⟨(R u57 Z2925 57),Z7084,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z491,(R Z4028 u8 8),Z491,Z491⟩,⟨Z1239,(R Z4972 u48 48),Z1239,Z1239⟩,⟨(R u37 Z1970 37),Z6227,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3158,Z7502,Z3158,Z3158⟩⟩,⟨⟨Z705,Z4276,Z705,Z705⟩,⟨(R u27 Z1399 27),(R (R Z5150 u14 14) u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2262 108),Z6536,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z964 91),(R Z4624 u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1590 91),(R Z5656 u48 48),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6892,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z335,Z3837,Z335,Z335⟩,⟨(R u118 Z1140 118),(R (R Z4806 u8 8) u48 48),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1848,Z6093,Z1848,Z1848⟩,⟨(R u121 Z2942 121),Z7135,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4100,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5081 u14 14) u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2055,Z6357,Z2055,Z2055⟩,⟨(R u128 Z3241 128),Z7635,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u47 Z737 47),(R Z4343 u48 48),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u21 Z1455 21),(R (R Z5184 u14 14) u124 124),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u48 48),Z6596,(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u48 48),(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u48 48)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z859 65),Z4432,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1513,Z5316,Z1513,Z1513⟩,⟨Z2561,Z6739,Z2561,Z2561⟩⟩,⟨⟨Z175,Z3694,Z175,Z175⟩,⟨Z1018,(R (R Z4712 u120 120) u124 124),Z1018,Z1018⟩,⟨Z1659,Z5975,Z1659,Z1659⟩,⟨Z2808,Z6972,Z2808,Z2808⟩⟩,⟨⟨Z402,Z3880,Z402,Z402⟩,⟨Z1194,(R Z4849 u8 8),Z1194,Z1194⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z6134,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨(R u121 Z2982 121),Z7239,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4156 u14 14),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1358,(R Z5103 u14 14),Z1358,Z1358⟩,⟨(R u46 Z2124 46),Z6454,(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z4504 u124 124),Z909,Z909⟩,⟨Z1538,Z5452,Z1538,Z1538⟩,⟨(R u118 Z2585 118),Z6771,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3750,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1044 21),(R (R Z4757 u8 8) u14 14),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1759,Z5998,Z1759,Z1759⟩,⟨(R Z2855 u120 120),Z7042,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z455,(R Z3995 u8 8),Z455,Z455⟩,⟨Z1216,(R Z4911 u14 14),Z1216,Z1216⟩,⟨(R u101 Z1932 101),Z6190,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z3116 57),Z7335,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4216,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1385 91),(R Z5125 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2194 u44 44),Z6498,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z932,Z4572,Z932,Z932⟩,⟨(R u27 Z1558 27),Z5550,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2683 116),Z6837,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z297,Z3791,Z297,Z297⟩,⟨Z1106,(R Z4785 u8 8),Z1106,Z1106⟩,⟨Z1815,Z6058,Z1815,Z1815⟩,⟨(R u57 Z2929 57),Z7093,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z499,(R Z4044 u8 8),Z499,Z499⟩,⟨(R Z1250 u120 120),(R Z5058 u14 14),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u37 Z1974 37),Z6245,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u128 (R u118 Z3186 118) 128),Z7512,(R u128 (R u118 Z3186 118) 128),(R u128 (R u118 Z3186 118) 128)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4300 u120 120),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u27 Z1403 27),(R Z5163 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6540,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3652,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z4644,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1597 91),Z5918,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u118 (R u101 Z2734 101) 118),Z6905,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨Z348,Z3854,Z348,Z348⟩,⟨(R u21 Z1149 21),(R Z4812 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6101,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2946,Z7178,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z531 27),Z4116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1324,(R Z5086 u14 14),Z1324,Z1324⟩,⟨(R Z2061 u120 120),Z6362,(R Z2061 u120 120),(R Z2061 u120 120)⟩,⟨(R u128 Z3294 128),Z7650,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z761,(R Z4360 u124 124),Z761,Z761⟩,⟨Z1470,(R (R Z5189 u14 14) u120 120),Z1470,Z1470⟩,⟨(R (R u47 (R Z2405 u45 45) 47) u48 48),Z6713,(R (R u47 (R Z2405 u45 45) 47) u48 48),(R (R u47 (R Z2405 u45 45) 47) u48 48)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4384,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1496,Z5210,Z1496,Z1496⟩,⟨(R u57 Z2493 57),Z6720,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z151,Z3660,Z151,Z151⟩,⟨Z985,(R (R Z4664 u48 48) u124 124),Z985,Z985⟩,⟨(R u16 Z1614 16),Z5956,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u118 Z2797 118),Z6918,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z382,Z3862,Z382,Z382⟩,⟨(R u21 Z1160 21),(R (R Z4822 u8 8) u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1857,Z6114,Z1857,Z1857⟩,⟨(R u57 Z2951 57),Z7204,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4128 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1344,(R Z5091 u14 14),Z1344,Z1344⟩,⟨(R u57 Z2074 57),Z6368,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7689,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,(R Z4456 u120 120),Z885,Z885⟩,⟨(R Z1525 u14 14),Z5420,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u116 Z2570 116),Z6752,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z180,Z3716,Z180,Z180⟩,⟨Z1026,(R (R Z4733 u8 8) u14 14),Z1026,Z1026⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5985,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2816,Z6983,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z408 1),(R Z3976 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1199,(R Z4857 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1893 101),Z6140,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7255,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4176 u14 14) u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1369 27),(R Z5109 u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2145 108),Z6459,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3343⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z918,Z4524,Z918,Z918⟩,⟨Z1543,(R Z5469 u120 120),Z1543,Z1543⟩,⟨(R Z2616 u52 52),Z6797,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3757,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z4764 u8 8) u14 14) u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1765,Z6023,Z1765,Z1765⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),Z7054,(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z475,(R Z4004 u8 8),Z475,Z475⟩,⟨(R Z1227 u8 8),Z4953,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6199,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u121 Z3137 121),Z7351,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z665,(R Z4244 u124 124),Z665,Z665⟩,⟨(R u91 Z1391 91),(R (R Z5134 u14 14) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2222 u111 111),Z6504,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z938 27),(R Z4596 u48 48),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u27 Z1570 27),Z5596,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R u116 Z2697 116) u124 124),Z6854,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3827,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1133,(R (R Z4795 u8 8) u120 120),Z1133,Z1133⟩,⟨Z1825,Z6066,Z1825,Z1825⟩,⟨(R u121 Z2934 121),Z7116,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z507,Z4064,Z507,Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5069 u14 14) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1997 101),Z6258,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u128 (R u118 Z3199 118) 128),Z7523,(R u128 (R u118 Z3199 118) 128),(R u128 (R u118 Z3199 118) 128)⟩⟩,⟨⟨(R u16 Z726 16),Z4319,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1425 91),(R (R (R Z5175 u14 14) u48 48) u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6569,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R Z4406 u120 120),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨Z1501,(R Z5228 u48 48),Z1501,Z1501⟩,⟨(R u121 Z2516 121),Z6729,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z164 u8 8),Z3666,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z995,(R Z4684 u124 124),Z995,Z995⟩,⟨(R u128 Z1636 128),Z5962,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u118 Z2801 118) u120 120),Z6947,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨Z389,Z3868,Z389,Z389⟩,⟨Z1167,(R Z4829 u8 8),Z1167,Z1167⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6125,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2955 57),Z7213,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4139 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1350,(R (R Z5095 u14 14) u48 48),Z1350,Z1350⟩,⟨(R u121 Z2100 121),Z6372,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3317,Z7710,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z35,Z35⟩,⟨Z898,Z4472,Z898,Z898⟩,⟨Z1529,Z5432,Z1529,Z1529⟩,⟨(R u118 (R u116 Z2578 116) 118),Z6756,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨Z186,Z3724,Z186,Z186⟩,⟨(R u116 Z1030 116),(R (R Z4744 u8 8) u48 48),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1712,Z5991,Z1712,Z1712⟩,⟨Z2829,Z6993,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z424 1),(R Z3982 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1203,(R (R Z4887 u8 8) u48 48),Z1203,Z1203⟩,⟨(R u101 Z1897 101),Z6170,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7310,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4184 u14 14),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),(R Z5114 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2158 108),Z6485,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,(R Z4540 u120 120),Z923,Z923⟩,⟨Z1548,(R Z5517 u120 120),Z1548,Z1548⟩,⟨(R u116 Z2626 116),Z6819,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z285,Z3776,Z285,Z285⟩,⟨Z1095,(R Z4769 u8 8),Z1095,Z1095⟩,⟨Z1787,Z6038,Z1787,Z1787⟩,⟨(R u57 Z2918 57),Z7060,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4016 u8 8),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1233,(R Z4959 u48 48),Z1233,Z1233⟩,⟨(R u37 Z1961 37),Z6204,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z3149 121),Z7362,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z670,Z4264,Z670,Z670⟩,⟨(R u27 Z1396 27),(R (R Z5141 u14 14) u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2256 108),Z6533,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z953 27),(R Z4612 u124 124),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u91 Z1584 91),Z5606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2712 37),Z6889,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z332,Z3832,Z332,Z332⟩,⟨(R u118 Z1137 118),(R Z4802 u8 8),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1845,Z6070,Z1845,Z1845⟩,⟨(R u121 Z2939 121),Z7126,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z511,Z4088,Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5076 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6353,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u47 Z3231 47),Z7544,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u47 (R u16 Z731 16) 47),Z4328,(R u47 (R u16 Z731 16) 47),(R u47 (R u16 Z731 16) 47)⟩,⟨Z1447,(R (R Z5180 u14 14) u124 124),Z1447,Z1447⟩,⟨(R (R u46 (R (R Z2352 u14 14) u45 45) 46) u48 48),Z6593,(R (R u46 (R (R Z2352 u14 14) u45 45) 46) u48 48),(R (R u46 (R (R Z2352 u14 14) u45 45) 46) u48 48)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z830,Z4420,Z830,Z830⟩,⟨Z1507,Z5237,Z1507,Z1507⟩,⟨Z2537,Z6736,Z2537,Z2537⟩⟩,⟨⟨Z172,Z3690,Z172,Z172⟩,⟨(R Z1011 u52 52),(R Z4700 u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1647 128),Z5966,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R u118 Z2805 118) u120 120),Z6951,(R (R u118 Z2805 118) u120 120),(R (R u118 Z2805 118) u120 120)⟩⟩,⟨⟨Z398,Z3876,Z398,Z398⟩,⟨Z1183,(R (R Z4842 u8 8) u48 48),Z1183,Z1183⟩,⟨(R u37 Z1878 37),Z6131,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2979 121),Z7230,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4150 u14 14),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1355,(R (R Z5099 u14 14) u124 124),Z1355,Z1355⟩,⟨Z2112,Z6450,Z2112,Z2112⟩,⟨Z3323,Z7774,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3548,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z4492,Z906,Z906⟩,⟨Z1534,Z5441,Z1534,Z1534⟩,⟨(R u116 Z2582 116),Z6768,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z191,Z3746,Z191,Z191⟩,⟨(R u116 Z1034 116),(R (R Z4754 u8 8) u14 14),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1734 u38 38),Z5995,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2850,Z7014,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z441 65),(R Z3991 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1210,(R Z4906 u14 14),Z1210,Z1210⟩,⟨(R u101 Z1902 101),Z6185,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z3106 57),Z7332,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z4196,(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1382 91),(R Z5121 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2170,Z6494,Z2170,Z2170⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z929,Z4560,Z929,Z929⟩,⟨Z1552,(R Z5538 u120 120),Z1552,Z1552⟩,⟨Z2646,Z6829,Z2646,Z2646⟩⟩,⟨⟨Z294,Z3784,Z294,Z294⟩,⟨(R u21 Z1100 21),(R Z4774 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1812,Z6047,Z1812,Z1812⟩,⟨(R u57 Z2926 57),Z7085,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z492,(R Z4032 u8 8),Z492,Z492⟩,⟨Z1241,(R Z4975 u120 120),Z1241,Z1241⟩,⟨(R u37 Z1971 37),Z6237,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u46 Z3168 46),Z7503,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z714,Z4284,Z714,Z714⟩,⟨(R u27 Z1400 27),(R (R Z5158 u14 14) u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2264 108),Z6537,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z4632,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1591 91),Z5661,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6893,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z343,Z3839,Z343,Z343⟩,⟨(R u118 Z1141 118),(R Z4807 u8 8),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u108 Z1849 108),Z6094,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2943 121),Z7137,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4104,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,(R Z5083 u14 14),Z1307,Z1307⟩,⟨(R Z2058 u120 120),Z6358,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u128 Z3246 128),Z7641,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u47 Z739 47),Z4348,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u21 Z1456 21),(R Z5185 u14 14),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u47 Z2401 47),Z6621,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z866 65),Z4436,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1515,Z5317,Z1515,Z1515⟩,⟨(R (R Z2562 u52 52) u54 54),Z6740,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z176,Z3696,Z176,Z176⟩,⟨(R u116 Z1019 116),(R Z4716 u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5976,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2810,Z6973,Z2810,Z2810⟩⟩,⟨⟨(R Z403 u80 80),Z3881,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1195 u85 85),(R (R Z4852 u8 8) u48 48),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1889 101),Z6136,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2998 u124 124),Z7240,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4160 u14 14),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1362 27),(R Z5104 u14 14),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u46 Z2134 46),Z6455,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,Z4508,Z910,Z910⟩,⟨Z1539,Z5454,Z1539,Z1539⟩,⟨(R u118 Z2586 118),Z6777,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3752,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1046 21),(R (R Z4758 u8 8) u14 14),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1760,Z5999,Z1760,Z1760⟩,⟨(R Z2856 u120 120),Z7043,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z459,(R Z3996 u8 8),Z459,Z459⟩,⟨Z1219,(R (R Z4914 u14 14) u48 48),Z1219,Z1219⟩,⟨(R u118 (R u101 Z1934 101) 118),Z6194,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,⟨(R u57 Z3118 57),Z7341,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z645,Z4220,Z645,Z645⟩,⟨(R u91 Z1387 91),(R Z5127 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),Z6499,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z933,(R Z4576 u120 120),Z933,Z933⟩,⟨(R u27 Z1559 27),(R Z5555 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2689 116),Z6839,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z298,Z3792,Z298,Z298⟩,⟨Z1107,(R Z4787 u8 8),Z1107,Z1107⟩,⟨Z1817,Z6060,Z1817,Z1817⟩,⟨(R u121 Z2930 121),Z7107,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z501,(R Z4048 u8 8),Z501,Z501⟩,⟨(R Z1251 u120 120),(R Z5059 u14 14),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u101 Z1985 101),Z6246,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u128 Z3188 128),Z7513,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4304 u124 124),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u27 Z1404 27),(R (R Z5165 u14 14) u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6561,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3653,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),Z4648,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1598 91),Z5946,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2738 101),Z6907,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z349,Z3858,Z349,Z349⟩,⟨(R u21 Z1150 21),(R Z4814 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z1853 108),Z6102,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2947 57),Z7179,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z534,Z4120,Z534,Z534⟩,⟨Z1325,(R Z5087 u14 14),Z1325,Z1325⟩,⟨(R Z2062 u120 120),Z6363,(R Z2062 u120 120),(R Z2062 u120 120)⟩,⟨(R u128 Z3300 128),Z7652,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z764,Z4364,Z764,Z764⟩,⟨Z1476,(R (R Z5190 u14 14) u124 124),Z1476,Z1476⟩,⟨(R (R u47 (R Z2406 u45 45) 47) u48 48),Z6714,(R (R u47 (R Z2406 u45 45) 47) u48 48),(R (R u47 (R Z2406 u45 45) 47) u48 48)⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43246 ok43246)
